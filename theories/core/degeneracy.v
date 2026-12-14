From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph treewidth minor.
From GraphTheory Require Import dom partition coloring degree treewidth_number.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Greedy Colorings and Degeneracy

Adding a vertex [x] to a set [A] increases the chromatic number by at
most what the neighbors of [x] in [A] can block: [x] either fits into
a color class of [A] it has no neighbor in, or it gets a new color
([chiU1]). Hence, if every non-empty subset of [A] has a vertex with
at most [k] neighbors in it ([A] is k-degenerate), then [χ(A) <= k.+1]
([degenerate_chi]). In particular [χ(G) <= Δ(G).+1] ([chi_maxdeg]). *)

Section Greedy.
Variable G : sgraph.
Implicit Types (A B : {set G}) (x : G) (k : nat).

Lemma chiU1 A x : χ(x |: A) <= maxn χ(A) #|N(x) :&: A|.+1.
Proof.
have [xA|xNA] := boolP (x \in A); first by rewrite (setU1_mem xA) leq_maxl.
case: (chiP A) => P colP _; have [partP _] := coloring_stabsetP _ _ colP.
have [/existsP[S /andP[SP disS]]|] := boolP [exists S in P, [disjoint S & N(x)]].
- have SA := partitionS partP SP.
  have stS : stable (x |: S).
    have /andP[_ /forall_inP/(_ S SP)/stableP stS] := colP.
    apply/stableP => u v /setU1P[->|uS] /setU1P[->|vS];
      [by rewrite sg_irrefl| | |exact: stS].
      by rewrite -in_opn (disjointFr disS).
    by rewrite sg_sym -in_opn (disjointFr disS).
  have disS' : [disjoint x |: S & A :\: S].
    rewrite disjointsU ?disjoints1 ?inE ?(negPf xNA) ?andbF //.
    by rewrite disjoint_sym disjoints_subset subsetDr.
  have := coloringU1 stS (setU1_neq x S) (coloringD1 colP SP) disS'.
  rewrite -setUA [S :|: _]setUC setDK // => /color_bound/leq_trans; apply.
  apply: leq_trans (leq_maxl _ _).
  by rewrite cardsU1 (cardsD1 S P) SP; case: (_ \in _).
- rewrite negb_exists_in => /forall_inP meet.
  apply: leq_trans (chiD1 (x |: A) (stable1 x)) _; rewrite setU1K //.
  apply: leq_trans (leq_maxr _ _); rewrite ltnS.
  apply: leq_trans (color_bound colP) _.
  pose f S := odflt x [pick y in S :&: N(x)].
  have fP S : S \in P -> f S \in S :&: N(x).
    by move=> /meet; rewrite -setI_eq0 /f; case: pickP => // h /set0Pn[y]; rewrite h.
  have injf : {in P &, injective f}.
    move=> S1 S2 /[dup] S1P /fP /setIP[yS1 _] /[dup] S2P /fP /setIP[yS2 _] eqf.
    have tP := partition_trivIset partP.
    by rewrite -(def_pblock tP S1P yS1) -(def_pblock tP S2P yS2) eqf.
  rewrite -(card_in_imset injf); apply/subset_leq_card/subsetP => _ /imsetP[S SP ->].
  have /setIP[fS fN] := fP S SP.
  by rewrite inE fN (subsetP (partitionS partP SP)).
Qed.

(** If every non-empty subset [B] of [A] contains a vertex with at most
[k] neighbors in [B], then [A] can be colored with [k.+1] colors. *)
Lemma degenerate_chi k A :
  (forall B, B \subset A -> B != set0 -> exists2 x, x \in B & #|N(x) :&: B| <= k) ->
  χ(A) <= k.+1.
Proof.
elim/(size_ind (fun A : {set G} => #|A|)) : A => A IH degA.
have [->|An0] := eqVneq A set0; first by rewrite chi0.
have [x xA degx] := degA A (subxx A) An0.
rewrite -(setD1K xA); apply: leq_trans (chiU1 _ _) _; rewrite geq_max.
apply/andP; split.
- apply: IH => [|B subB]; first by rewrite (cardsD1 x A) xA.
  by apply: degA; apply: subset_trans subB (subsetDl _ _).
- rewrite ltnS; apply: leq_trans degx; apply/subset_leq_card.
  by rewrite setIS // subsetDl.
Qed.

(** Greedy coloring: [Δ(G).+1] colors suffice. *)
Lemma chi_maxdeg : χ(G) <= Δ(G).+1.
Proof.
rewrite -chiT; apply: degenerate_chi => B _ /set0Pn[x xB]; exists x => //.
by apply: leq_trans (leq_maxdeg x); rewrite /deg subset_leq_card ?subsetIl.
Qed.

End Greedy.
