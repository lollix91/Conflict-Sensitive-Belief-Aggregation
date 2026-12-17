%% ============================================================
%% Conflict-sensitive belief aggregation for probabilistic L-DINF
%% Core library: source-wise core conditioning, quality-weighted linear
%% pool, logarithmic comparator, disagreement statistics (Delta, R), the
%% guarded acceptance test and the mental-state transitions
%% (record / accept / defer) of the paper.
%%
%% Representation
%%   world            any ground term
%%   Dist             list of World-Prob pairs (probability mass function)
%%   Event            list of worlds (a subset of the cell X_i(w))
%%   source(Id,R,D)   origin Id, declared quality coefficient R>0, mass D
%%   Core             list of worlds (certified integrity core C_i(w))
%% ============================================================
:- module(aggregation, [
    mass/3, prob_in/3, normalize/2, complement/3, intersect_events/2,
    sources_from_messages/2,
    pool_packet/3, packet_pool/2, packet_chi/2, packet_minz/2,
    packet_lambdas/2, packet_zs/2, packet_hats/2, packet_core/2,
    event_stats/3, tv_dispersion/2, log_pool/2, bayes_update/3,
    raw_pool/2, condition_after_pool/3, push_forward/3,
    default_policy/1, guard_checks/9, packet_or_undefined/3, revise/6, verdict/2,
    initial_state/2, deliberate/9, state_gamma/2, state_records/2,
    state_pending/2, state_budget/2, cons/3, gamma_events/2,
    ge/2, le/2
]).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(option)).

eps(1.0e-9).
ge(A, B) :- eps(E), A >= B - E.
le(A, B) :- eps(E), A =< B + E.

%% ---- elementary measure helpers -----------------------------------------
prob_in(Dist, W, P) :- ( memberchk(W-P0, Dist) -> P = P0 ; P = 0 ).

mass(Dist, Event, M) :-
    foldl(add_if_in(Event), Dist, 0, M).
add_if_in(Event, W-P, A0, A) :- ( memberchk(W, Event) -> A is A0 + P ; A = A0 ).

normalize(Dist, Norm) :-
    foldl([_-P,A0,A]>>(A is A0+P), Dist, 0, Z), Z > 0,
    maplist(div_by(Z), Dist, Norm).
div_by(Z, W-P, W-Q) :- Q is P / Z.

complement(Space, Event, Comp) :- exclude([W]>>memberchk(W, Event), Space, Comp).

intersect_events([], []) :- !.
intersect_events([E], E) :- !.
intersect_events([E|Es], I) :-
    intersect_events(Es, I0), include([W]>>memberchk(W, I0), E, I).

push_forward(T, Dist, Out) :-
    findall(Y, (member(W-_, Dist), call(T, W, Y)), Ys0), sort(Ys0, Ys),
    findall(Y-M, (member(Y, Ys),
                  aggregate_all(sum(P), (member(W-P, Dist), call(T, W, Y)), M)), Out).

%% ---- provenance: a packet is a set of origins, not of messages ----------
%% messages: msg(Origin, Version, R, Dist). The latest version per origin
%% is the designated distribution; repeats never create new origins.
sources_from_messages(Messages, Sources) :-
    findall(O, member(msg(O,_,_,_), Messages), Os0), list_to_set(Os0, Os),
    maplist(latest(Messages), Os, Sources).
latest(Messages, O, source(O, R, D)) :-
    findall(V-(R0-D0), member(msg(O,V,R0,D0), Messages), Vs),
    msort(Vs, Sorted), last(Sorted, _-(R-D)).

%% ---- packet: conditioning on the core, weights, pool --------------------
%% packet(Core, Lams, Zs, Hats, Chi, MinZ, Pool)
%% Fails when the packet is empty or some admitted origin has zero core mass
%% (the pooled measure is undefined and acceptance is blocked).
pool_packet(Core, Sources, packet(Core, Lams, Zs, Hats, Chi, MinZ, Pool)) :-
    Sources \== [],
    foldl([source(_,R,_),A0,A]>>(R > 0, A is A0+R), Sources, 0, Sum),
    maplist(weight_of(Sum), Sources, Lams),
    maplist(core_cond(Core), Sources, Zs, Hats),
    maplist([_-Z]>>(Z > 0), Zs),
    foldl(leak, Lams, Zs, 0, Chi),
    findall(Z, member(_-Z, Zs), ZL), min_list(ZL, MinZ),
    maplist(pool_world(Lams, Hats), Core, PoolL),
    Pool = PoolL.

weight_of(Sum, source(Id,R,_), Id-L) :- L is R / Sum.
core_cond(Core, source(Id,_,D), Id-Z, Id-Hat) :-
    mass(D, Core, Z),
    ( Z > 0 -> findall(W-P, (member(W, Core), prob_in(D, W, P0), P is P0/Z), Hat) ; Hat = [] ).
leak(Id-L, Id2-Z, A0, A) :- Id == Id2, A is A0 + L*(1-Z).
pool_world(Lams, Hats, W, W-P) :-
    foldl(pool_term(Hats, W), Lams, 0, P).
pool_term(Hats, W, Id-L, A0, A) :- memberchk(Id-H, Hats), prob_in(H, W, P), A is A0 + L*P.

packet_pool(packet(_,_,_,_,_,_,P), P).
packet_chi(packet(_,_,_,_,C,_,_), C).
packet_minz(packet(_,_,_,_,_,M,_), M).
packet_lambdas(packet(_,L,_,_,_,_,_), L).
packet_zs(packet(_,_,Z,_,_,_,_), Z).
packet_hats(packet(_,_,_,H,_,_,_), H).
packet_core(packet(C,_,_,_,_,_,_), C).

%% ---- event statistics: support b, disagreement Delta, range R -----------
event_stats(Packet, Event, stats(B, Delta, R, Bs)) :-
    packet_pool(Packet, Pool), packet_hats(Packet, Hats), packet_lambdas(Packet, Lams),
    mass(Pool, Event, B),
    findall(Id-Bs1, (member(Id-H, Hats), mass(H, Event, Bs1)), Bs),
    foldl(dev(Bs, B), Lams, 0, Delta),
    findall(X, member(_-X, Bs), Xs), max_list(Xs, Mx), min_list(Xs, Mn), R is Mx - Mn.
dev(Bs, B, Id-L, A0, A) :- memberchk(Id-Bs1, Bs), A is A0 + L*abs(Bs1 - B).

%% packet-level dispersion sum_s lambda_s TV(p_s, p^L)
tv_dispersion(Packet, D) :-
    packet_pool(Packet, Pool), packet_hats(Packet, Hats), packet_lambdas(Packet, Lams),
    foldl(tvterm(Pool, Hats), Lams, 0, D).
tvterm(Pool, Hats, Id-L, A0, A) :-
    memberchk(Id-H, Hats),
    foldl(absdiff(H), Pool, 0, S), A is A0 + L*0.5*S.
absdiff(H, W-P, A0, A) :- prob_in(H, W, Q), A is A0 + abs(P-Q).

%% ---- comparators / classical results ------------------------------------
%% geometric pool on the core (requires strictly positive conditioned masses)
log_pool(Packet, LogDist) :-
    packet_core(Packet, Core), packet_hats(Packet, Hats), packet_lambdas(Packet, Lams),
    findall(W-U, (member(W, Core), foldl(geo(Hats, W), Lams, 1, U)), Un),
    maplist([_-U]>>(U > 0), Un),
    normalize(Un, LogDist).
geo(Hats, W, Id-L, A0, A) :- memberchk(Id-H, Hats), prob_in(H, W, P), A is A0 * P**L.

bayes_update(Dist, Lik, Out) :-
    findall(W-Q, (member(W-P, Dist), memberchk(W-V, Lik), Q is P*V), Un),
    normalize(Un, Out).

%% raw (unconditioned) linear pool over the full cell
raw_pool(Sources, Raw) :-
    foldl([source(_,R,_),A0,A]>>(A is A0+R), Sources, 0, Sum),
    Sources = [source(_,_,D0)|_], findall(W, member(W-_, D0), Ws),
    findall(W-P, (member(W, Ws),
                  foldl(raw_term(W, Sum), Sources, 0, P)), Raw).
raw_term(W, Sum, source(_,R,D), A0, A) :- prob_in(D, W, P), A is A0 + (R/Sum)*P.

condition_after_pool(Raw, Core, Cond) :-
    mass(Raw, Core, Z), Z > 0,
    findall(W-P, (member(W, Core), prob_in(Raw, W, P0), P is P0/Z), Cond).

%% ---- guarded acceptance --------------------------------------------------
%% Policy: option list. Keys: theta_m, kappa, eta, tau, zeta,
%% joint(Issue-ThetaJ) (optional, repeated).
default_policy([theta_m(0.80), kappa(0.10), eta(0.30), tau(0.10), zeta(0.50)]).

%% gamma entries: g(Issue, Name, Event, Epoch)
gamma_events(Gamma, Events) :- findall(E, member(g(_,_,E,_), Gamma), Events).

cons(Core, Gamma, Event) :-
    gamma_events(Gamma, Es0), intersect_events([Core, Event|Es0], I), I \== [].

%% guard_checks(+Policy,+Ctx,+Budget,+Packet,+Issue,+Event,+Gamma,-Stats,-Checks)
%% Ctx = ctx(Enabled, Cost). Checks = list of Name-Bool (Eq. acc-guard).
guard_checks(Pol, ctx(Enabled, Cost), Budget, Packet, Issue, Event, Gamma, Stats, Checks) :-
    option(theta_m(ThM), Pol), option(kappa(Ka), Pol), option(eta(Et), Pol),
    option(tau(Ta), Pol), option(zeta(Ze), Pol),
    event_stats(Packet, Event, Stats), Stats = stats(B, D, R, _),
    packet_chi(Packet, Chi), packet_minz(Packet, MinZ), packet_core(Packet, Core),
    packet_pool(Packet, Pool),
    ( cons(Core, Gamma, Event) -> Cons = true ; Cons = false ),
    ( memberchk(joint(Issue-ThJ), Pol)
    -> findall(E, member(g(Issue,_,E,_), Gamma), IE),
       intersect_events([Event|IE], JE), mass(Pool, JE, JM),
       ( ge(JM, ThJ) -> Joint = true ; Joint = false )
    ;  Joint = true ),
    bool(Enabled == true, En), bool(Cost =< Budget, Af),
    bool(ge(MinZ, Ze), Fl), bool(le(Chi, Ta), Lk), bool(ge(B, ThM), Su),
    bool(le(D, Ka), Dl), bool(le(R, Et), Rg),
    Checks = [enabled-En, affordable-Af, core_floor-Fl, core_leakage-Lk,
              support-Su, disagreement-Dl, range-Rg, consistent-Cons, joint-Joint].

bool(Goal, true) :- call(Goal), !.
bool(_, false).

verdict(Checks, V) :-
    findall(N, member(N-false, Checks), Failed),
    ( Failed == [] -> V = pass ; V = blocked(Failed) ).

%% ---- mental state --------------------------------------------------------
%% state(Gamma, Records, Pending, Budget); records are graded-ledger entries
%% rec(Issue,Name,Epoch,b,Delta,R,Chi,Zs,Sources,Lambdas).
initial_state(Budget, state([], [], [], Budget)).
state_gamma(state(G,_,_,_), G).
state_records(state(_,R,_,_), R).
state_pending(state(_,_,P,_), P).
state_budget(state(_,_,_,B), B).

%% deliberate(+Pol,+Ctx,+State0,+Issue,+Name,+Event,+Epoch,+Packet,-Result)
%% Ctx = ctx(Enabled, Cost): enabling predicate E(i,m,w) and the declared cost
%% C_1 of each mental action; the budget B_1 is part of the state.
%% One deliberation runs the mental actions of Sec. "State transformations":
%%   record_d(phi)  (if enabled and affordable) adds the graded record r;
%%   accept_d(phi)  if Eq. (acc-guard) holds on the post-record state;
%%   defer_d(phi)   if the guard fails although support >= theta_M
%%                  (conflict / integrity), and the action is affordable.
%% Every executed action subtracts Cost from the budget.
%% Result = result(State, Outcome, Stats, Checks), Outcome in
%%   accepted | deferred | graded_only | unavailable | undefined
deliberate(_, _, State, _, _, _, _, undefined, result(State, undefined, none, [pool-false])).
deliberate(Pol, Ctx, state(G0,Rs0,Ps0,B0), Issue, Name, Event, Epoch, Packet, Result) :-
    Packet \== undefined,
    Ctx = ctx(Enabled, Cost),
    ( ( Enabled \== true ; Cost > B0 )
    -> guard_checks(Pol, Ctx, B0, Packet, Issue, Event, G0, Stats, Checks),
       Result = result(state(G0,Rs0,Ps0,B0), unavailable, Stats, Checks)
    ;  B1 is B0 - Cost,
       guard_checks(Pol, Ctx, B1, Packet, Issue, Event, G0, Stats, Checks),
       Stats = stats(B, D, R, _),
       packet_chi(Packet, Chi), packet_zs(Packet, Zs), packet_lambdas(Packet, Ls),
       findall(Id, member(Id-_, Ls), Ids),
       Rs = [rec(Issue,Name,Epoch,B,D,R,Chi,Zs,Ids,Ls)|Rs0],
       verdict(Checks, V), option(theta_m(ThM), Pol), B2 is B1 - Cost,
       ( V == pass
       -> exclude([pend(_,N,_)]>>(N == Name), Ps0, Ps1),
          Result = result(state([g(Issue,Name,Event,Epoch)|G0], Rs, Ps1, B2), accepted, Stats, Checks)
       ; ge(B, ThM), Cost =< B1
       -> Result = result(state(G0, Rs, [pend(Issue,Name,Epoch)|Ps0], B2), deferred, Stats, Checks)
       ;  Result = result(state(G0, Rs, Ps0, B1), graded_only, Stats, Checks) ) ).

%% packet_or_undefined(+Core,+Sources,-Packet): `undefined` when the packet
%% is empty or some admitted origin has zero core mass (review, no acceptance)
packet_or_undefined(Core, Sources, P) :-
    ( pool_packet(Core, Sources, P0) -> P = P0 ; P = undefined ).

%% revise(+Pol,+Ctx,+State0,+Packets,-State): explicit revision transition.
%% Packets = list Issue-(Packet-Epoch) of the newest valid packets. The new
%% ledger keeps, in the original commitment order, exactly the commitments that
%% still pass the full guard (support, Delta, R, chi, zeta, Cons, JointOK)
%% against the newest packet of their issue; dropped commitments are reported.
%% Graded records are kept as historical snapshots.
revise(Pol, ctx(En,_), state(G0,Rs,Ps,B), Packets, state(G,Rs,Ps,B), Dropped) :-
    reverse(G0, Oldest),
    foldl(revise_one(Pol, ctx(En,0), B, Packets), Oldest, []-[], GRev-Dropped),
    G = GRev.
revise_one(Pol, Ctx, B, Packets, g(I,N,E,Ep0), G0-D0, G-D) :-
    ( memberchk(I-(Pk-Ep), Packets) -> true ; Pk = undefined, Ep = Ep0 ),
    ( Pk \== undefined,
      guard_checks(Pol, Ctx, B, Pk, I, E, G0, _, Ch), verdict(Ch, pass)
    -> G = [g(I,N,E,Ep)|G0], D = D0
    ;  G = G0, D = [N|D0] ).
