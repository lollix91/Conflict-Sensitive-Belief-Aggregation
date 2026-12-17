%% ============================================================
%% Patient-centred practical selector with decision certificate
%% (hard predicates, cognitive requirements Cog, reliability gate theta_A,
%% score = b_rho*rho + b_P*P - b_C*C - b_D*D, fixed tie-break by name).
%% ============================================================
:- module(selector, [select_action/5, score/3, cog_missing/3, beta_update/3, beta_mean/2]).
:- use_module(library(lists)).
:- use_module(library(apply)).

%% cand(Name, Rho, Pref, Cost, Delay, Hard, Req)
%%   Hard : true/false, verified eligibility/consent/authorization (Boolean)
%%   Req  : categorical beliefs (names) that must be in the accepted ledger
score(cand(_,Rho,Pref,Cost,Delay,_,_), weights(Br,Bp,Bc,Bd), S) :-
    S is Br*Rho + Bp*Pref - Bc*Cost - Bd*Delay.

cog_missing(Gamma, Req, Missing) :-
    findall(N, (member(N, Req), \+ memberchk(g(_,N,_,_), Gamma)), Missing).

%% select_action(+Gamma,+Cands,+ThetaA,+Weights,-Result)
%% Result = selected(Name, Score, Table) | bottom(Table)
%% Table rows: row(Name, Status, Score); Status = admitted | excluded(Reason)
select_action(Gamma, Cands, ThetaA, W, Result) :-
    maplist(classify(Gamma, ThetaA, W), Cands, Rows),
    findall(S-Name, member(row(Name, admitted, S), Rows), Adm),
    ( Adm == []
    -> Result = bottom(Rows)
    ;  %% maximize score; ties broken by the fixed total order on names
       findall(NS-Name, (member(S-Name, Adm), NS is -S), Keyed),
       msort(Keyed, [_-Best|_]), memberchk(S0-Best, Adm),
       Result = selected(Best, S0, Rows) ).

classify(Gamma, ThetaA, W, C, row(Name, Status, S)) :-
    C = cand(Name,Rho,_,_,_,Hard,Req), score(C, W, S),
    cog_missing(Gamma, Req, Missing),
    ( Hard \== true            -> Status = excluded(hard)
    ; Missing \== []           -> Status = excluded(cog(Missing))
    ; Rho + 1.0e-9 < ThetaA    -> Status = excluded(reliability)
    ; Status = admitted ).

%% Optional Beta-Bernoulli model of the action reliability rho (separate from
%% source pooling): rho = alpha/(alpha+beta); a verified outcome updates it.
beta_mean(beta(A,B), M) :- M is A/(A+B).
beta_update(beta(A,B), success, beta(A1,B)) :- A1 is A+1.
beta_update(beta(A,B), failure, beta(A,B1)) :- B1 is B+1.
