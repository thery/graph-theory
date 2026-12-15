From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph dom coloring.
From GraphTheory Require Import degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Ramsey's Theorem and Turán's Theorem

Every set of at least ['C(s + t, s)] vertices contains a clique of
size [s.+1] or a stable set of size [t.+1] ([ramsey]): a vertex [x] of
[A] either has many neighbors in [A], where a clique extends by [x]
([omega_opn]), or many non-neighbors, where a stable set extends by [x]
([alpha_opn]). In the usual form, [#|G| >= 'C(s + t - 2, s - 1)]
implies [ω(G) >= s] or [α(G) >= t] ([Ramsey]). In particular every
graph with 6 vertices has a triangle or a stable set of size 3
([ramsey33]), and the 5-cycle shows that 6 is optimal
([ramsey33_sharp]).

A graph without a clique of size [r.+1] on [n] vertices has at most
[(r - 1) n^2 / 2r] edges ([Turan]). Take [x] of maximum degree: every
edge has an end outside [N(x)] or lies in the graph induced on [N(x)]
([edges_opn]), which has no clique of size [r] ([omega_induced_opn]),
so induction on [r] concludes. For [r = 2], a triangle-free graph has
at most [n^2 / 4] edges ([Mantel]). *)

(** ** Ramsey's theorem *)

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

(** A graph with an edge has a clique of size 2. *)
Lemma omega_edge (G : sgraph) (x y : G) : x -- y -> 1 < ω(G).
Proof.
move=> xy; have := @clique_bound G [set x; y] [set: G].
rewrite cards2 sg_edgeNeq // omegaT; apply; rewrite !inE subsetT.
by apply/cliqueP/clique2.
Qed.

(** A graph with a triangle has a clique of size 3, and a graph without
triangle has no clique of size 3. *)
Lemma omega_triangle (G : sgraph) (x y z : G) :
  x -- y -> y -- z -> z -- x -> 2 < ω(G).
Proof.
move=> xy yz zx; rewrite -omegaT.
apply: leq_trans (clique_bound (K := [set x; y; z]) _).
  rewrite -setUA cardsU1 cards2 !inE negb_or (sg_edgeNeq xy) (sg_edgeNeq yz).
  by rewrite eq_sym (sg_edgeNeq zx).
rewrite inE subsetT /=; apply/cliqueP => s t; rewrite !inE.
by do 2![move=> /orP[/orP[]|]/eqP->]; rewrite ?eqxx // => _; rewrite 1?sg_sym.
Qed.

Lemma omega_le2 (G : sgraph) :
  (forall x y z : G, x -- y -> y -- z -> z -- x -> False) -> ω(G) <= 2.
Proof.
move=> noT; rewrite -omegaT; case: omegaP => K /maxclique_clique clK.
rewrite leqNgt; apply/negP => /card_gt2P [x [y [z [[xK yK zK] [xy yz zx]]]]].
exact: noT (clK x y xK yK xy) (clK y z yK zK yz) (clK z x zK xK zx).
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

(** The cycle on the vertices ['I_n] (for [n >= 3]) *)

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
apply/eqP; rewrite eqn_leq (@omega_edge (cycle_graph 5) ord0 ord_max) // andbT.
apply: omega_le2.
by move=> [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?].
Qed.

Lemma alpha_cycle5 : α(cycle_graph 5) = 2.
Proof.
rewrite -alphaT -omega_compl omegaT; apply/eqP; rewrite eqn_leq.
rewrite (@omega_edge (compl (cycle_graph 5)) ord0 (@Ordinal 5 2 isT)) // andbT.
apply: omega_le2.
by move=> [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?] [[|[|[|[|[|//]]]]] ?].
Qed.

Lemma ramsey33_sharp : exists G : sgraph, [/\ #|G| = 5, ω(G) < 3 & α(G) < 3].
Proof.
by exists (cycle_graph 5); rewrite card_cycle_graph omega_cycle5 alpha_cycle5.
Qed.

(** ** Turán's theorem *)

Lemma edges_opn (G : sgraph) (x : G) :
  #|E(G)| <= #|E(induced N(x))| + \sum_(y in ~: N(x)) deg y.
Proof.
have leS : #|\bigcup_(y in ~: N(x)) star y| <= \sum_(y in ~: N(x)) deg y.
  elim/big_rec2: _ => [|y n U _ leU]; first by rewrite cards0.
  exact: leq_trans (leq_card_setU _ _) (leq_add (eq_leq (card_star y)) leU).
pose f (e : {set induced N(x)}) := val @: e.
apply: leq_trans (leq_add (leq_imset_card f _) leS).
apply: leq_trans (leq_card_setU _ _); apply/subset_leq_card/subsetP => e.
case/edgesP => u [v [-> uv]].
have [uN|uN] := boolP (u \in N(x)); last first.
  apply/setUP; right; apply/bigcupP; exists u; first by rewrite inE.
  by apply/imsetP; exists v; rewrite ?inE.
have [vN|vN] := boolP (v \in N(x)); last first.
  apply/setUP; right; apply/bigcupP; exists v; first by rewrite inE.
  by apply/imsetP; exists u; rewrite ?inE 1?sgP // setUC.
apply/setUP; left; apply/imsetP; exists [set Sub u uN; Sub v vN].
  by rewrite in_edges induced_edge.
by rewrite /f imsetU1 imset_set1.
Qed.

Lemma omega_induced_opn (G : sgraph) (x : G) : ω(induced N(x)) < ω(G).
Proof.
rewrite -omegaT (omega_isubgraph (induced_isubgraph N(x))) -omegaT.
suff -> : [set induced_isubgraph N(x) z | z in [set: induced N(x)]] =
          N(x) :&: [set: G] by apply: omega_opn.
by rewrite setIT -[RHS]setE; exact: imset_valT.
Qed.

Fact turan_arith p d k e m :
  m <= e + k * d -> 2 * p.+1 * e <= p * d ^ 2 ->
  2 * p.+2 * m <= p.+1 * (d + k) ^ 2.
Proof.
move=> hm he; rewrite -(leq_pmul2l (ltn0Sn p)) mulnCA.
apply: (@leq_trans (2 * p.+2 * (p.+1 * (e + k * d)))).
  by rewrite leq_pmul2l ?muln_gt0 // leq_pmul2l.
apply: (@leq_trans (p.+2 * (p * d ^ 2) + 2 * p.+2 * (p.+1 * k * d))).
  rewrite [p.+1 * _]mulnDr mulnDr -[p.+1 * k * d]mulnA leq_add2r.
  by rewrite [2 * p.+2]mulnC -mulnA leq_pmul2l // mulnA.
have eL : p.+2 * (p * d ^ 2) + 2 * p.+2 * (p.+1 * k * d) =
    p.+2 * p * d ^ 2 + 2 * p.+1 * (p.+1 * k * d) + 2 * (p.+1 * k * d).
  by rewrite mulnA -addnA -mulnDl -mulnSr.
have eR : p.+1 * (p.+1 * (d + k) ^ 2) =
    p.+2 * p * d ^ 2 + 2 * p.+1 * (p.+1 * k * d) + ((p.+1 * k) ^ 2 + d ^ 2).
  have sqS : p.+1 ^ 2 = (p.+2 * p).+1.
    by rewrite -mulnn mulSn mulnSr mulSn -addnS addnA addnC.
  rewrite mulnA mulnn -expnMn mulnDr sqrnD expnMn sqS mulSn.
  rewrite [p.+1 * d * _]mulnC [_ * (p.+1 * d)]mulnCA [2 * (p.+1 * _)]mulnA.
  move: (p.+2 * p * d ^ 2) (2 * p.+1 * _) ((p.+1 * k) ^ 2) => A B C.
  by rewrite [d ^ 2 + A]addnC -!addnA [d ^ 2 + _]addnC [C + B]addnC -addnA.
by rewrite eL eR leq_add2l; exact: nat_Cauchy.
Qed.

Theorem Turan (G : sgraph) r :
  ω(G) <= r -> 2 * r * #|E(G)| <= r.-1 * #|G| ^ 2.
Proof.
elim: r G => [|r IH] G leGr; first by rewrite muln0 mul0n.
have [->|[e eE]] := set_0Vmem E(G); first by rewrite cards0 muln0.
have [u [v [_ uv]]] := edgesP _ eE.
case: r IH leGr => [|r] IH leGr.
  by have := omega_edge uv; rewrite ltnNge leGr.
have [|x Dx] := @eq_maxdeg G; first by apply/card_gt0P; exists u.
have := IH _ (leq_trans (omega_induced_opn x) leGr); rewrite card_sig => leH.
rewrite -(subnKC (ltnW (deg_lt_card x))) /=; apply: turan_arith leH.
apply: leq_trans (edges_opn x) _; rewrite leq_add2l.
apply: (@leq_trans (\sum_(y in ~: N(x)) Δ(G))).
  by apply: leq_sum => y _; exact: leq_maxdeg.
by rewrite sum_nat_const Dx cardsCs setCK.
Qed.

Corollary Mantel (G : sgraph) : ω(G) <= 2 -> #|E(G)| <= #|G| ^ 2 %/ 4.
Proof. by move=> /Turan; rewrite mul1n leq_divRL // mulnC. Qed.
