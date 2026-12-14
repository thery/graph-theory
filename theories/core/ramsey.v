From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph dom coloring.
From GraphTheory Require Import degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Ramsey's Theorem

Every set of at least ['C(s + t, s)] vertices contains a clique of
size [s.+1] or a stable set of size [t.+1] ([ramsey]): a vertex [x] of
[A] either has many neighbors in [A], where a clique extends by [x]
([omega_opn]), or many non-neighbors, where a stable set extends by [x]
([alpha_opn]). In the usual form, [#|G| >= 'C(s + t - 2, s - 1)]
implies [ω(G) >= s] or [α(G) >= t] ([Ramsey]). In particular every
graph with 6 vertices has a triangle or a stable set of size 3
([ramsey33]), and the 5-cycle shows that 6 is optimal
([ramsey33_sharp]). *)

Section Ramsey.
Variable G : sgraph.
Implicit Types (A : {set G}) (x : G).

Lemma omega_opn A x : x \in A -> ω(N(x) :&: A) < ω(A).
Proof.
move=> xA; case: omegaP => K; rewrite !inE -andbA => /and3P[subK clK _].
have xNK : x \notin K by apply/negP => /(subsetP subK); rewrite !inE sg_irrefl.
rewrite -add1n -[1 + _]/(true + #|K|) -xNK -cardsU1; apply: clique_bound.
rewrite !inE subUset sub1set xA (subset_trans subK) ?subsetIr //=.
apply/cliqueP/cliqueU1; [exact: subset_trans subK (subsetIl _ _)|exact/cliqueP].
Qed.

End Ramsey.

Lemma alpha_opn (G : sgraph) (A : {set G}) (x : G) :
  x \in A -> α(A :\ x :\: N(x)) < α(A).
Proof.
move=> xA; have := @omega_opn (compl G) A x xA; rewrite !omega_compl.
suff -> : N(compl G; x) :&: A = A :\ x :\: N(x) :> {set G} by [].
apply/setP => y; rewrite !inE /= /edge_rel /=.
by rewrite eq_sym andbA [(y != x) && _]andbC.
Qed.

Lemma sub_alpha (G : sgraph) (A B : {set G}) : A \subset B -> α(A) <= α(B).
Proof.
by move=> subAB; rewrite -!omega_compl; exact: (@sub_omega (compl G)).
Qed.

Theorem ramsey (G : sgraph) (A : {set G}) s t :
  'C(s + t, s) <= #|A| -> s < ω(A) \/ t < α(A).
Proof.
elim: s t A => [|s IHs] t A.
  by rewrite bin0 card_gt0 => A0; left; rewrite lt0n omega_eq0.
elim: t A => [|t IHt] A.
  by rewrite addn0 binn card_gt0 => A0; right; rewrite lt0n alpha_eq0.
rewrite addSn binS -addSnnS => leCA.
have [x xA] : exists x, x \in A.
  apply/set0Pn; rewrite -card_gt0 (leq_trans _ leCA) //.
  by rewrite addn_gt0 bin_gt0 leq_addr.
have cardA : #|A| = (#|N(x) :&: A| + #|A :\ x :\: N(x)|).+1.
  rewrite (cardsD1 x A) xA -(cardsID N(x) (A :\ x)) add1n.
  suff -> : (A :\ x) :&: N(x) = N(x) :&: A by [].
  apply/setP => y; rewrite !inE andbC.
  by case: eqVneq => // ->; rewrite sg_irrefl.
have [leN|ltN] := leqP 'C(s.+1 + t, s) #|N(x) :&: A|.
  case: (IHs t.+1 (N(x) :&: A)); first by rewrite -addSnnS.
    by left; exact: leq_trans (omega_opn xA).
  by move=> lta; right; exact: leq_trans lta (sub_alpha (subsetIr _ _)).
case: (IHt (A :\ x :\: N(x))).
- rewrite -(leq_add2r 'C(s.+1 + t, s)) (leq_trans leCA) // cardA -addSn addnC.
  by rewrite leq_add2l.
- move=> ltw; left; apply: leq_trans ltw (sub_omega _).
  exact: subset_trans (subsetDl _ _) (subsetDl _ _).
- by right; exact: leq_trans (alpha_opn xA).
Qed.

Theorem Ramsey (G : sgraph) s t :
  0 < s -> 0 < t -> 'C(s + t - 2, s - 1) <= #|G| -> s <= ω(G) \/ t <= α(G).
Proof.
case: s t => [|s] [|t] // _ _; rewrite addSn addnS !subSS !subn0 -cardsT.
by rewrite -omegaT -alphaT; exact: ramsey.
Qed.

Lemma ramsey33 (G : sgraph) : 6 <= #|G| -> 3 <= ω(G) \/ 3 <= α(G).
Proof. exact: (@Ramsey G 3 3). Qed.

Definition cycle_rel n :=
  [rel x y : 'I_n | (x != y) && ((x.+1 %% n == y) || (y.+1 %% n == x))].

Lemma cycle_sym n : symmetric (@cycle_rel n).
Proof. by move=> x y; rewrite /= eq_sym orbC. Qed.

Lemma cycle_irrefl n : irreflexive (@cycle_rel n).
Proof. by move=> x; rewrite /= eqxx. Qed.

Definition cycle_graph n := SGraph (@cycle_sym n) (@cycle_irrefl n).

Lemma card_cycle_graph n : #|cycle_graph n| = n.
Proof. exact: card_ord. Qed.

Lemma omega_cycle5 : ω(cycle_graph 5) = 2.
Proof.
apply/eqP; rewrite eqn_leq; apply/andP; split.
- rewrite -omegaT; case: omegaP => K /maxclique_clique clK.
  rewrite leqNgt; apply/negP => /card_gt2P [x [y [z [[xK yK zK] [xy yz zx]]]]].
  move: (clK x y xK yK xy) (clK y z yK zK yz) (clK z x zK xK zx).
  by case: x y z {xK yK zK xy yz zx}
     => [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?].
- have := @clique_bound (cycle_graph 5) [set ord0; ord_max] [set: _].
  rewrite cards2 omegaT; apply; rewrite !inE subsetT.
  by apply/cliqueP/clique2.
Qed.

Lemma alpha_cycle5 : α(cycle_graph 5) = 2.
Proof.
apply/eqP; rewrite eqn_leq; apply/andP; split.
- rewrite -alphaT; case: alphaP => S /maxstabset_stable /stableP stS.
  rewrite leqNgt; apply/negP => /card_gt2P [x [y [z [[xS yS zS] [xy yz zx]]]]].
  move: (stS x y xS yS) (stS y z yS zS) (stS z x zS xS) xy yz zx.
  by case: x y z {xS yS zS}
     => [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?].
- have := @stabset_bound (cycle_graph 5) [set ord0; @Ordinal 5 2 isT] [set: _].
  rewrite cards2 alphaT; apply; rewrite !inE subsetT.
  by apply/stableP => u v; rewrite !inE => /orP[] /eqP-> /orP[] /eqP->.
Qed.

Lemma ramsey33_sharp : exists G : sgraph, [/\ #|G| = 5, ω(G) < 3 & α(G) < 3].
Proof.
by exists (cycle_graph 5); rewrite card_cycle_graph omega_cycle5 alpha_cycle5.
Qed.
