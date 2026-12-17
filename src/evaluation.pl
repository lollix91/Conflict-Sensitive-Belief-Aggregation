%% ============================================================
%% Randomized verification of the formal properties of the paper.
%% Every proposition/theorem is checked on N random finite packets
%% (fixed seed), and the effect of the conflict guards is quantified.
%% These are implementation-consistency checks, not clinical evidence.
%%
%% Run:  swipl -q -g main -t halt src/evaluation.pl
%% ============================================================
:- use_module(aggregation).
:- use_module(selector).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(random)).

num_trials(2000).
seed(2026).

%% ---- random generators ----------------------------------------------------
rnd(Lo, Hi, X) :- random(R), X is Lo + R*(Hi-Lo).
rnd_int(Lo, Hi, X) :- random_between(Lo, Hi, X).

worlds(N, Ws) :- numlist(1, N, Ws).

%% random pmf; Zero = allow exact zeros on some worlds
rnd_dist(Ws, Zero, D) :-
    findall(W-U, (member(W, Ws), rnd(0, 1, U0),
                  ( Zero == true, U0 < 0.25 -> U = 0 ; U is U0 + 0.001 )), Un),
    ( normalize(Un, D) -> true ; rnd_dist(Ws, Zero, D) ).

rnd_core(Ws, Core) :-
    findall(W, (member(W, Ws), random(R), R < 0.7), C0),
    ( C0 == [] -> random_member(W1, Ws), Core = [W1] ; Core = C0 ).

rnd_event(Ws, E) :- findall(W, (member(W, Ws), random(R), R < 0.5), E).

rnd_sources(Ws, Core, Zero, Sources) :-
    rnd_int(1, 5, K), numlist(1, K, Ids),
    maplist(rnd_source(Ws, Core, Zero), Ids, Sources).
rnd_source(Ws, Core, Zero, Id, source(Id, R, D)) :-
    rnd(0.5, 5, R), repeat, rnd_dist(Ws, Zero, D),
    mass(D, Core, Z), Z > 0.001, !.

%% a random scenario: worlds, core, sources, packet
scenario(Zero, Ws, Core, Srcs, Pk) :-
    rnd_int(3, 7, N), worlds(N, Ws), rnd_core(Ws, Core),
    rnd_sources(Ws, Core, Zero, Srcs),
    pool_packet(Core, Srcs, Pk).

%% ---- reporting -------------------------------------------------------------
:- dynamic result/3.
check(Name, Goal) :-
    num_trials(N),
    aggregate_all(count, between(1, N, _), _),
    findall(ok, (between(1, N, _), ( catch(Goal, _, fail) -> true ; (print_fail(Name), fail) )), Oks),
    length(Oks, K), assertz(result(Name, K, N)),
    format("~w~t~58|~d/~d~n", [Name, K, N]).
print_fail(_).

%% existence claims: the property must hold for at least one random instance
exists(Name, Goal) :-
    num_trials(N),
    findall(ok, (between(1, N, _), catch(Goal, _, fail)), Oks), length(Oks, K),
    ( K > 0 -> assertz(result(Name, N, N)) ; assertz(result(Name, 0, N)) ),
    format("~w~t~58|witnesses in ~d/~d trials~n", [Name, K, N]).

%% ---- properties --------------------------------------------------------------
p_coherence :-
    scenario(true, Ws, Core, _, Pk), packet_pool(Pk, Pool), packet_hats(Pk, Hats),
    foldl([_-P,A0,A]>>(A is A0+P), Pool, 0, S), ge(S, 1), le(S, 1),
    rnd_event(Ws, E), complement(Ws, E, Ec),
    mass(Pool, E, M), mass(Pool, Ec, Mc), ge(M+Mc, 1), le(M+Mc, 1),
    findall(B, (member(_-H, Hats), mass(H, E, B)), Bs),
    min_list(Bs, Mn), max_list(Bs, Mx), ge(M, Mn), le(M, Mx), Core = Core.

p_projection :-
    scenario(true, _Ws, _Core, _, Pk), packet_pool(Pk, Pool), packet_hats(Pk, Hats),
    packet_lambdas(Pk, Lams),
    Tm = [W,Y]>>(Y is W mod 2),
    push_forward(Tm, Pool, Lhs),
    findall(Y-P, (member(Y, [0,1]),
                  foldl(proj_term(Tm, Hats, Y), Lams, 0, P)), Rhs0),
    include([_-P]>>(P > 0), Rhs0, Rhs), samedist(Lhs, Rhs).
proj_term(Tm, Hats, Y, Id-L, A0, A) :-
    memberchk(Id-H, Hats), push_forward(Tm, H, PH), prob_in(PH, Y, P), A is A0 + L*P.
samedist(A, B) :-
    forall(member(W-P, A), (prob_in(B, W, Q), ge(P, Q), le(P, Q))),
    forall(member(W-P, B), (prob_in(A, W, Q), ge(P, Q), le(P, Q))).

p_delta :-
    scenario(true, Ws, _, _, Pk), rnd_event(Ws, E), complement(Ws, E, Ec),
    event_stats(Pk, E, stats(_, D, R, _)), event_stats(Pk, Ec, stats(_, Dc, Rc, _)),
    ge(D, Dc), le(D, Dc), ge(R, Rc), le(R, Rc), le(D, 0.5), le(R, 1).

p_two_source :-
    rnd_int(3, 6, N), worlds(N, Ws), rnd_core(Ws, Core),
    rnd(0.5, 5, R1), rnd(0.5, 5, R2),
    repeat, rnd_dist(Ws, true, D1), mass(D1, Core, Z1), Z1 > 0.001,
    repeat, rnd_dist(Ws, true, D2), mass(D2, Core, Z2), Z2 > 0.001, !,
    pool_packet(Core, [source(a,R1,D1), source(b,R2,D2)], Pk), rnd_event(Ws, E),
    event_stats(Pk, E, stats(_, D, R, Bs)), memberchk(a-B1, Bs), memberchk(b-B2, Bs),
    L is R1/(R1+R2), Exp is 2*L*(1-L)*abs(B1-B2),
    ge(D, Exp), le(D, Exp), ge(R, abs(B1-B2)), le(R, abs(B1-B2)).

p_tv :-
    scenario(true, Ws, _, _, Pk), rnd_event(Ws, E),
    event_stats(Pk, E, stats(_, D, _, _)), tv_dispersion(Pk, T), le(D, T).

p_core_order :-
    scenario(true, _, Core, Srcs, Pk),
    raw_pool(Srcs, Raw), condition_after_pool(Raw, Core, After),
    packet_zs(Pk, Zs), packet_hats(Pk, Hats), packet_lambdas(Pk, Lams),
    foldl(eff_sum(Zs), Lams, 0, Den),
    findall(W-P, (member(W, Core),
                  foldl(eff_term(Zs, Hats, W, Den), Lams, 0, P)), Eff),
    samedist(After, Eff).
eff_sum(Zs, Id-L, A0, A) :- memberchk(Id-Z, Zs), A is A0 + L*Z.
eff_term(Zs, Hats, W, Den, Id-L, A0, A) :-
    memberchk(Id-Z, Zs), memberchk(Id-H, Hats), prob_in(H, W, P), A is A0 + (L*Z/Den)*P.

p_core_order_differs :-   % existence: source-first != pool-first in general
    scenario(true, Ws, Core, Srcs, Pk), Core \== Ws,
    packet_pool(Pk, Pool), raw_pool(Srcs, Raw), condition_after_pool(Raw, Core, After),
    \+ samedist(Pool, After).

p_stability :-
    rnd_int(3, 6, N), worlds(N, Ws), rnd_sources(Ws, Ws, false, Srcs),
    pool_packet(Ws, Srcs, Pk),
    maplist(perturb(Ws), Srcs, Srcs2), pool_packet(Ws, Srcs2, Pk2),
    rnd_event(Ws, E), packet_lambdas(Pk, Lams),
    event_stats(Pk, E, stats(B, D, R, Bs)), event_stats(Pk2, E, stats(B2, D2, R2, Bs2)),
    foldl(epsterm(Bs, Bs2), Lams, 0, SumE),
    findall(Ep, (member(Id-X, Bs), memberchk(Id-Y, Bs2), Ep is abs(X-Y)), Eps), max_list(Eps, MaxE),
    le(abs(B-B2), SumE), le(abs(D-D2), 2*SumE), le(abs(R-R2), 2*MaxE).
perturb(Ws, source(Id,R,D), source(Id,R,D2)) :-
    rnd_dist(Ws, false, Q), rnd(0, 0.5, T),
    findall(W-P, (member(W-P0, D), prob_in(Q, W, Q0), P is (1-T)*P0 + T*Q0), D2).
epsterm(Bs, Bs2, Id-L, A0, A) :- memberchk(Id-X, Bs), memberchk(Id-Y, Bs2), A is A0 + L*abs(X-Y).

p_log_bayes :-
    rnd_int(3, 6, N), worlds(N, Ws), rnd_sources(Ws, Ws, false, Srcs),
    pool_packet(Ws, Srcs, Pk), log_pool(Pk, G),
    findall(W-V, (member(W, Ws), rnd(0.2, 3, V)), Lik),
    bayes_update(G, Lik, Lhs),
    maplist(upd(Lik), Srcs, Srcs2), pool_packet(Ws, Srcs2, Pk2), log_pool(Pk2, Rhs),
    samedist(Lhs, Rhs).
upd(Lik, source(I,R,D), source(I,R,D2)) :- bayes_update(D, Lik, D2).

p_linear_not_bayes :-    % existence: linear pool does not commute with Bayes
    rnd_int(3, 5, N), worlds(N, Ws), rnd_sources(Ws, Ws, false, Srcs),
    length(Srcs, K), K >= 2,
    pool_packet(Ws, Srcs, Pk), packet_pool(Pk, P),
    findall(W-V, (member(W, Ws), rnd(0.2, 3, V)), Lik),
    bayes_update(P, Lik, Lhs),
    maplist(upd(Lik), Srcs, Srcs2), pool_packet(Ws, Srcs2, Pk2), packet_pool(Pk2, Rhs),
    \+ samedist(Lhs, Rhs).

p_duplicates :-
    scenario(true, Ws, Core, Srcs, Pk),
    findall(msg(Id,1,R,D), member(source(Id,R,D), Srcs), Ms),
    random_member(msg(Id,_,R,D), Ms), Rep = [msg(Id,1,R,D), msg(Id,1,R,D)],
    append(Ms, Rep, Ms2),
    sources_from_messages(Ms2, S2), sort(S2, SortedS2), sort(Srcs, SortedS),
    SortedS2 == SortedS,
    pool_packet(Core, S2, Pk2), rnd_event(Ws, E),
    event_stats(Pk, E, stats(B, D1, R1, _)), event_stats(Pk2, E, stats(Bb, D2, R2, _)),
    ge(B, Bb), le(B, Bb), ge(D1, D2), le(D1, D2), ge(R1, R2), le(R1, R2).

p_single_source :-
    rnd_int(3, 6, N), worlds(N, Ws), rnd_core(Ws, Core),
    rnd_source(Ws, Core, true, 1, S), pool_packet(Core, [S], Pk),
    packet_pool(Pk, Pool), packet_hats(Pk, [_-H]), samedist(Pool, H),
    rnd_event(Ws, E), event_stats(Pk, E, stats(_, D, R, _)), le(D, 0), le(R, 0).

%% random acceptance sequences keep the ledger consistent
p_consistency :-
    rnd_int(3, 6, N), worlds(N, Ws), rnd_core(Ws, Core),
    default_policy(Pol0), Pol = [theta_m(0.5), kappa(0.5), eta(1.0), tau(1.0), zeta(0.01)|Pol0],
    initial_state(100, S0),
    rnd_int(3, 10, Steps), numlist(1, Steps, Is),
    foldl(rnd_step(Pol, Ws, Core), Is, S0, S),
    state_gamma(S, G),
    ( G == [] -> true
    ; gamma_events(G, Es), intersect_events([Core|Es], I), I \== [] ),
    \+ ( member(g(_,_,E1,_), G), member(g(_,_,E2,_), G), complement(Ws, E1, C1),
         C1 == E2, E1 \== [] ).
rnd_step(Pol, Ws, Core, I, S0, S) :-
    rnd_sources(Ws, Core, true, Srcs), pool_packet(Core, Srcs, Pk), rnd_event(Ws, E),
    deliberate(Pol, ctx(true,1), S0, d, ev(I), E, e0, Pk, result(S, _, _, _)).

%% fixed-state threshold monotonicity 
p_monotone :-
    scenario(true, Ws, Core, _, Pk), rnd_event(Ws, E),
    default_policy(Base),
    Pol1 = [joint(d-0.5)|Base], Ctx = ctx(true,1),
    Pol2 = [theta_m(0.1), kappa(0.5), eta(1.0), tau(1.0), zeta(0.01), joint(d-0.1)],
    guard_checks(Pol1, Ctx, 10, Pk, d, E, [], _, C1),
    guard_checks(Pol2, Ctx, 10, Pk, d, E, [], _, C2),
    ( verdict(C1, pass) -> verdict(C2, pass) ; true ), Core = Core.


%% Prop. 6: equal reports and core at w and v give equal pool and Delta
p_invariance :-
    scenario(true, Ws, Core, Srcs, Pk), copy_term(Srcs, Srcs2),
    pool_packet(Core, Srcs2, Pk2), rnd_event(Ws, E),
    packet_pool(Pk, P1), packet_pool(Pk2, P2), samedist(P1, P2),
    event_stats(Pk, E, stats(_, D1, _, _)), event_stats(Pk2, E, stats(_, D2, _, _)),
    ge(D1, D2), le(D1, D2).

%% Prop. 8: deferral never adds a categorical belief; after a new epoch the
%% guard is evaluated anew on the new packet only
p_deferral :-
    rnd_int(3, 6, N), worlds(N, Ws),
    default_policy(Pol), initial_state(20, S0),
    rnd_sources(Ws, Ws, true, Srcs), pool_packet(Ws, Srcs, Pk), rnd_event(Ws, E),
    deliberate(Pol, ctx(true,1), S0, d, phi, E, e0, Pk, result(S1, O1, _, _)),
    state_gamma(S0, G0), state_gamma(S1, G1),
    ( O1 == accepted -> true ; G1 == G0 ),
    rnd_sources(Ws, Ws, true, Srcs2), pool_packet(Ws, Srcs2, Pk2),
    deliberate(Pol, ctx(true,1), S1, d, phi, E, e1, Pk2, result(S2, O2, _, Ch2)),
    state_gamma(S2, G2),
    ( O2 == accepted -> verdict(Ch2, pass), memberchk(g(d,phi,_,e1), G2) ; G2 == G1 ).

%% undefined pool (an origin with zero core mass) never yields acceptance
p_undefined :-
    rnd_int(3, 6, N), worlds(N, Ws), repeat, rnd_core(Ws, Core), Core \== Ws, !,
    rnd_sources(Ws, Core, true, Srcs), complement(Ws, Core, Out), length(Out, L),
    findall(W-P, (member(W, Out), P is 1/L), Bad),
    packet_or_undefined(Core, [source(bad,1,Bad)|Srcs], Pk), Pk == undefined,
    default_policy(Pol), initial_state(10, S0), rnd_event(Ws, E),
    deliberate(Pol, ctx(true,1), S0, d, phi, E, e0, Pk, result(S, undefined, _, _)),
    state_gamma(S, []).

%% Prop. 11: the selector returns a maximizer satisfying every gate, or bottom
p_selector :-
    rnd_int(1, 5, K), numlist(1, K, Ids),
    findall(cand(I,Rho,P,C,D,H,Req),
            ( member(I, Ids), rnd(0.5,0.95,Rho), rnd(0,1,P), rnd(0,0.6,C), rnd(0,1,D),
              ( random(X), X < 0.8 -> H = true ; H = false ),
              ( random(Y), Y < 0.5 -> Req = [] ; Req = [b1] ) ), Cs),
    ( random(Z), Z < 0.5 -> G = [g(d,b1,[1],e0)] ; G = [] ),
    W = weights(100,20,15,15), ThA = 0.8,
    select_action(G, Cs, ThA, W, Res),
    findall(S-I, ( member(C, Cs), C = cand(I,Rho,_,_,_,true,Req), ge(Rho, ThA),
                   cog_missing(G, Req, []), score(C, W, S) ), Adm),
    ( Adm == [] -> Res = bottom(_)
    ; Res = selected(Best, SB, _), memberchk(SB-Best, Adm),
      forall(member(S2-_, Adm), ge(SB, S2)) ).

%% revision keeps the ledger consistent with the core and drops failing commitments
p_revise :-
    rnd_int(3, 6, N), worlds(N, Ws), rnd_core(Ws, Core),
    Pol = [theta_m(0.5), kappa(0.5), eta(1.0), tau(1.0), zeta(0.01)],
    initial_state(100, S0), numlist(1, 5, Is),
    foldl(rnd_step(Pol, Ws, Core), Is, S0, S),
    rnd_sources(Ws, Core, true, Srcs), pool_packet(Core, Srcs, Pk),
    revise(Pol, ctx(true,1), S, [d-(Pk-e1)], S2, _),
    state_gamma(S2, G2),
    ( G2 == [] -> true ; gamma_events(G2, Es), intersect_events([Core|Es], I), I \== [] ),
    forall(member(g(_,_,E,_), G2), (event_stats(Pk, E, stats(B,_,_,_)), ge(B, 0.5))).

%% ---- guard effect: what a threshold-only acceptor would have accepted ---------
guard_effect(Mode) :-
    default_policy(Pol), num_trials(N0), N is N0*5,
    Ctx = ctx(true, 1),
    findall(Out,
        ( between(1, N, _), scen(Mode, Ws, Pk), rnd_event(Ws, E),
          guard_checks(Pol, Ctx, 10, Pk, d, E, [], _, Ch), verdict(Ch, V),
          memberchk(support-Su, Ch),
          ( Su == true, V == pass -> Out = accepted
          ; Su == true -> V = blocked(F), Out = blocked(F)
          ; Out = below_threshold ) ), Outs),
    length(Outs, Tot),
    count(accepted, Outs, Ac), count(below_threshold, Outs, Be),
    SupportOk is Tot - Be, Blocked is SupportOk - Ac,
    include([blocked(F)]>>memberchk(disagreement, F), Outs, ByD), length(ByD, ND),
    include([blocked(F)]>>memberchk(range, F), Outs, ByR), length(ByR, NR),
    include([blocked(F)]>>(memberchk(range, F), \+ memberchk(disagreement, F)), Outs, OnlyR),
    length(OnlyR, NOnlyR),
    include([blocked(F)]>>memberchk(core_leakage, F), Outs, ByL), length(ByL, NL),
    include([blocked(F)]>>memberchk(core_floor, F), Outs, ByZ), length(ByZ, NZ),
    format("~nGuard effect on ~d random (packet, event) pairs, default policy, ~w:~n", [Tot, Mode]),
    format("  support >= theta_M (threshold-only would accept) : ~d~n", [SupportOk]),
    format("  accepted by the full guard                       : ~d~n", [Ac]),
    format("  blocked despite sufficient support               : ~d (~1f%)~n",
           [Blocked, 100*Blocked/max(1,SupportOk)]),
    format("    by disagreement Delta : ~d~n    by range R            : ~d (R alone: ~d)~n    by core leakage chi   : ~d~n    by core floor zeta    : ~d~n",
           [ND, NR, NOnlyR, NL, NZ]).
scen(random_core, Ws, Pk) :- scenario(true, Ws, _, _, Pk).
scen(full_core, Ws, Pk) :-
    rnd_int(3, 7, N), worlds(N, Ws), rnd_sources(Ws, Ws, true, Srcs), pool_packet(Ws, Srcs, Pk).
count(X, L, N) :- include(==(X), L, M), length(M, N).

%% Deterministic counter-examples quoted in the paper
paper_examples :-
    format("~nPaper examples:~n"),
    Ws = [x,y,z],
    pool_packet(Ws, [source(a,1,[x-0.90,y-0.05,z-0.05]), source(b,1,[x-0.05,y-0.90,z-0.05])], Pk),
    packet_pool(Pk, Pool), mass(Pool, [x,y], L), log_pool(Pk, G), mass(G, [x,y], Gm),
    format("  unanimity: linear pool mu(E)=~4f, logarithmic mu(E)=~4f (paper: 0.95 / ~~0.895)~n", [L, Gm]),
    true.

core_order_example :-
    %% two equal-weight sources, z1=0.9 and z2=0.1, mu1(E|C)=1, mu2(E|C)=0
    Ws = [e, c0, out],
    S1 = source(s1,1,[e-0.9, c0-0.0, out-0.1]), S2 = source(s2,1,[e-0.0, c0-0.1, out-0.9]),
    pool_packet([e,c0], [S1,S2], Pk), packet_pool(Pk, Pool), mass(Pool, [e], First),
    raw_pool([S1,S2], Raw), condition_after_pool(Raw, [e,c0], After), mass(After, [e], Second),
    format("  conditioning order: source-first ~4f, pool-first ~4f (paper: 0.5 / 0.9)~n", [First, Second]),
    Ws = Ws.

main :-
    seed(S), set_random(seed(S)),
    format("== Randomized verification of the formal properties (seed ~d) ==~n", [S]),
    check('Prop 1  coherence, convex envelope, unanimity', p_coherence),
    check('Prop 2  projection/marginalization compatibility', p_projection),
    check('Prop 3  Delta(not phi)=Delta(phi), Delta<=1/2, R<=1', p_delta),
    check('Prop 3  two-source identity Delta=2L(1-L)|b1-b2|', p_two_source),
    check('Prop 4  Delta <= TV dispersion', p_tv),
    check('Thm 1   conditioning-order identity (effective weights)', p_core_order),
    exists('Thm 1   source-first differs from pool-first', p_core_order_differs),
    check('Thm 2   bounded sensitivity of b, Delta, R', p_stability),
    check('Prop 5  duplicate-origin resistance', p_duplicates),
    check('Prop 6  epistemic-state invariance', p_invariance),
    check('Prop 7  single-source reduction', p_single_source),
    check('Thm 3   ledger consistency under guarded acceptance', p_consistency),
    check('Prop 8  non-interference of deferral, fresh re-evaluation', p_deferral),
    check('Def 3/7 undefined pool blocks acceptance', p_undefined),
    check('Prop 9  fixed-state threshold monotonicity', p_monotone),
    check('Prop 10 log pool externally Bayesian', p_log_bayes),
    exists('Prop 10 linear pool does not commute with Bayes', p_linear_not_bayes),
    check('Prop 11 selector soundness (maximizer or bottom)', p_selector),
    check('Revision keeps ledger consistent with the core', p_revise),
    paper_examples, core_order_example, guard_effect(random_core), guard_effect(full_core),
    ( result(_, K, N), K < N -> format("~nSOME CHECKS FAILED~n"), halt(1)
    ; format("~nAll checks passed.~n") ).
