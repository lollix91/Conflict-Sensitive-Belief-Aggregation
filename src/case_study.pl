%% ============================================================
%% Worked case study of the paper (Section "Illustrative Case Study"):
%% two organizational origins s1 (r=3) and s2 (r=2) report on
%%   d_fit  : compatible(lee), compatible(smith)
%%   d_slot : available(partner_slot)
%% Epoch e0: partner slot is deferred (conflict); epoch e1: refreshed
%% reports are accepted and the teleconsultation is selected.
%%
%% Run:  swipl -q -g main -t halt src/case_study.pl
%% ============================================================
:- use_module(aggregation).
:- use_module(selector).
:- use_module(library(lists)).
:- use_module(library(apply)).

%% ---- product-of-Bernoulli joints over named boolean attributes -----------
%% worlds are lists of 0/1 flags (lee, smith, partner_slot); an attribute a
%% source does not report on gets the neutral marginal 0.5
bern_joint(Ps, Dist) :-
    length(Ps, N), length(Ws, N),
    findall(Ws-P, (maplist([X]>>member(X,[0,1]), Ws), prod(Ps, Ws, P)), Dist).
prod([], [], 1).
prod([P|Ps], [X|Xs], Q) :- prod(Ps, Xs, Q0), ( X =:= 1 -> Q is Q0*P ; Q is Q0*(1-P) ).

space(N, Ws) :- length(W, N), findall(W, maplist([X]>>member(X,[0,1]), W), Ws).
%% event: attribute I (1-based) is true
attr_true(N, I, Ev) :- space(N, Ws), include([W]>>nth1(I, W, 1), Ws, Ev).

%% ---- policy, weights, thresholds -----------------------------------------
policy([theta_m(0.80), kappa(0.10), eta(0.30), tau(0.10), zeta(0.50),
        joint(d_fit-0.80), joint(d_slot-0.80)]).
ctx(ctx(true, 1)).            % enabled mental actions, unit cost; budget is in the state
theta_a(0.80).
weights(weights(100, 20, 15, 15)).

%% ---- evidence packets ----------------------------------------------------
fit_sources(source(s1,3,D1), source(s2,2,D2)) :-
    bern_joint([0.66, 0.95, 0.5], D1), bern_joint([0.81, 0.85, 0.5], D2).
slot_sources(e0, [source(s1,3,D1), source(s2,2,D2)]) :-
    bern_joint([0.5, 0.5, 0.98], D1), bern_joint([0.5, 0.5, 0.58], D2).
slot_sources(e1, [source(s1,3,D1), source(s2,2,D2)]) :-
    bern_joint([0.5, 0.5, 0.94], D1), bern_joint([0.5, 0.5, 0.91], D2).

%% ---- candidates (Table tab:decisions) -------------------------------------
candidates([ cand(local_visit,      0.66, 0.75, 0.45, 0.85, true, []),
             cand(teleconsultation, 0.88, 0.70, 0.25, 0.20, true,
                  [compatible(smith), available(partner_slot)]),
             cand(partner_visit,    0.79, 0.42, 0.35, 0.45, true,
                  [compatible(smith), available(partner_slot)]) ]).

main :-
    policy(Pol), ctx(Ctx), initial_state(10, S0),
    format("== Conflict-sensitive belief aggregation: case study ==~n~n"),
    %% ---------- d_fit, epoch e0 ----------
    fit_sources(F1, F2), space(3, Core2),
    packet_or_undefined(Core2, [F1, F2], PFit),
    attr_true(3, 1, EvLee), attr_true(3, 2, EvSmith),
    step(Pol, Ctx, S0, d_fit, compatible(lee),   EvLee,   e0, PFit, S1),
    step(Pol, Ctx, S1, d_fit, compatible(smith), EvSmith, e0, PFit, S2),
    %% ---------- d_slot, epoch e0 (conflict) ----------
    slot_sources(e0, Sl0), Core1 = Core2,
    packet_or_undefined(Core1, Sl0, PSlot0), attr_true(3, 3, EvSlot),
    step(Pol, Ctx, S2, d_slot, available(partner_slot), EvSlot, e0, PSlot0, S3),
    format("~n-- selector before evidence repair --~n"),
    run_selector(S3),
    %% ---------- d_slot, epoch e1 (refreshed evidence) ----------
    slot_sources(e1, Sl1), packet_or_undefined(Core1, Sl1, PSlot1),
    step(Pol, Ctx, S3, d_slot, available(partner_slot), EvSlot, e1, PSlot1, S4),
    format("~n-- selector after evidence repair --~n"),
    Sel = S4, run_selector(Sel),
    %% ---------- joint issue (mixture of product joints) ----------
    bern_joint([0.5, 0.95, 0.98], J1), bern_joint([0.5, 0.85, 0.58], J2),
    pool_packet(Core2, [source(s1,3,J1), source(s2,2,J2)], PJ),
    attr_true(3, 2, EA), attr_true(3, 3, EB), intersect_events([EA, EB], EAB),
    packet_pool(PJ, PoolJ),
    mass(PoolJ, EAB, JAB), mass(PoolJ, EA, MA), mass(PoolJ, EB, MB), Prod is MA*MB,
    format("~n-- joint issue d_fit,slot: mu(A&B)=~4f vs mu(A)*mu(B)=~4f --~n", [JAB, Prod]),
    %% ---------- logarithmic comparator on the initial slot packet ----------
    log_pool(PSlot0, LP), mass(LP, EvSlot, LB),
    format("-- logarithmic comparator on e0 slot packet: ~4f --~n", [LB]),
    %% ---------- counterfactuals ----------
    candidates(Cs0), weights(W), theta_a(ThA),
    state_gamma(S4, G4),
    maplist(no_consent, Cs0, CsNC),
    select_action(G4, CsNC, ThA, W, RNC),
    format("~n-- counterfactual: no teleconsultation consent -> ~w~n", [RNC]),
    select_action(G4, Cs0, 0.75, W, RLow),
    format("-- counterfactual: theta_A = 0.75 -> ~w~n", [RLow]),
    %% ---------- revision against the newest packets keeps both commitments ----
    revise(Pol, Ctx, S4, [d_fit-(PFit-e0), d_slot-(PSlot1-e1)], _, Dropped),
    format("-- revision against newest packets: dropped ~w --~n", [Dropped]),
    %% ---------- optional Beta-Bernoulli update of rho (teleconsultation) ----
    beta_mean(beta(22,3), R0),
    beta_update(beta(22,3), success, BS), beta_mean(BS, RS),
    beta_update(beta(22,3), failure, BF), beta_mean(BF, RF),
    format("-- Beta(22,3): rho=~4f, after success ~4f, after failure ~4f --~n", [R0, RS, RF]),
    %% ---------- certificate ----------
    print_certificate(S4).

no_consent(cand(teleconsultation,A,B,C,D,_,R), cand(teleconsultation,A,B,C,D,false,R)) :- !.
no_consent(C, C).

step(Pol, Ctx, S0, Issue, Name, Event, Epoch, Packet, S) :-
    deliberate(Pol, Ctx, S0, Issue, Name, Event, Epoch, Packet, result(S, Out, Stats, Checks)),
    findall(N, member(N-false, Checks), FN),
    ( Stats == none -> format("~w ~w @~w: pooled measure undefined -> ~w~n", [Issue, Name, Epoch, Out])
    ; Stats = stats(B, D, R, _), packet_chi(Packet, Chi), packet_minz(Packet, MinZ),
      format("~w ~w @~w: b=~3f Delta=~4f R=~3f chi=~3f minz=~3f -> ~w ~w~n",
           [Issue, Name, Epoch, B, D, R, Chi, MinZ, Out, FN]) ).

run_selector(State) :-
    state_gamma(State, G), candidates(Cs), weights(W), theta_a(ThA),
    select_action(G, Cs, ThA, W, Res),
    ( Res = selected(N, S, Rows) -> format("selected: ~w (score ~2f)~n", [N, S])
    ; Res = bottom(Rows), format("selected: bottom (escalation)~n") ),
    forall(member(row(N1, St, S1), Rows), format("  ~w: ~w, score ~2f~n", [N1, St, S1])).

print_certificate(State) :-
    state_gamma(State, G), state_records(State, Rs), state_pending(State, Ps),
    format("~n== Decision certificate (evidence trail) ==~n"),
    format("accepted ledger:~n"), forall(member(g(I,N,_,E), G), format("  ~w ~w @~w~n", [I,N,E])),
    format("graded records (all epochs):~n"),
    forall(member(rec(I,N,E,B,D,R,Chi,_,Ids,Ls), Rs),
           format("  ~w ~w @~w b=~4f Delta=~4f R=~3f chi=~3f sources=~w weights=~w~n",
                  [I,N,E,B,D,R,Chi,Ids,Ls])),
    format("pending proposals: ~w~n", [Ps]).
