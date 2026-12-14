From mathcomp Require Import all_boot.
From GraphTheory Require Import preliminaries digraph sgraph.
From GraphTheory Require Import connectivity degree.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Vertex and Edge Connectivity

The vertex connectivity [κ(G)] is the largest [k] such that [G] is
[k]-connected (see [kconnected] in connectivity.v). Since
[k.-connected G] requires [k < #|G|], we have [κ('K_n) = n.-1], and
[κ(G)] is [0] on the empty graph. We prove Whitney's theorem (the
global version of Menger's theorem): [G] is [k]-connected iff
[k < #|G|] and any two distinct vertices are joined by [k]
independent paths.

The edge connectivity [λ(G)] is the least number of edges whose
removal disconnects [G]; it is [0] if [G] has at most one vertex. We
prove Whitney's inequalities [κ(G) <= λ(G) <= δ(G)]. *)

(** ** Separators after deleting an edge *)

Section DelEdgeSeparates.
Variable (G : diGraph).
Implicit Types (x y z : G) (S : {set G}).

Lemma separates_split x y z S :
  z \notin S -> separates x y S -> separates x z S \/ separates z y S.
Proof.
move=> zS [xS yS sepS].
have [/separatesP|] := boolP (separatesb x z S); first by left.
rewrite /separatesb xS zS /= negb_forall => /existsP [p /exists_inPn pS].
right; split => // q; have [u] := sepS (pcat p q).
by rewrite mem_pcat => /orP [/pS/negP|]; [|exists u].
Qed.

Lemma del_edge_separates a b c x y S : c \in [set a; b] -> x != c -> y != c ->
  separates (G := del_edge a b) x y S -> separates x y (c |: S).
Proof.
move=> cab xDc yDc [xS yS sepS]; apply: separatesI.
split; rewrite ?in_setU1 ?negb_or ?xDc ?yDc // => p Ip.
case: (del_edge_path_case a b Ip) => [[p1] [p2] [Ep _ _]|[p1] Ep].
- exists c; rewrite ?setU11 // mem_path Ep mem_cat.
  case/set2P: cab => ->; rewrite -!(@mem_path (del_edge a b)).
  + by rewrite path_end.
  + by rewrite path_begin orbT.
- have [u up uS] := sepS p1; exists u; last by rewrite in_setU1 uS orbT.
  by rewrite mem_path Ep -(@mem_path (del_edge a b)).
Qed.

End DelEdgeSeparates.

(** ** Vertex connectivity *)

Section VConnectivity.
Variable G : sgraph.
Implicit Types (x y : G) (S : {set G}).

Definition vconnectivity := \max_(k < #|G| | kconnectedb k G) k.

Lemma kconnected_vconnectivity k : k.-connected G -> k <= vconnectivity.
Proof.
move=> kG; have [ltkG _] := kG.
by apply: (leq_bigmax_cond (Ordinal ltkG)); apply/kconnectedP.
Qed.

Lemma vconnectivity_kconnected : 0 < #|G| -> vconnectivity.-connected G.
Proof.
move=> G0; have /(eq_bigmax_cond val) [i /kconnectedP iG E] :
  0 < #|[pred k : 'I_#|G| | kconnectedb k G]|.
  apply/card_gt0P; exists (Ordinal G0); apply/kconnectedP; split => // S _.
by rewrite /vconnectivity E.
Qed.

Lemma vconnectivityP k :
  0 < #|G| -> reflect (k.-connected G) (k <= vconnectivity).
Proof.
move=> G0; apply: (iffP idP) => [le_k|]; last exact: kconnected_vconnectivity.
apply: (@kconnectedW (vconnectivity - k)); rewrite subnKC //.
exact: vconnectivity_kconnected.
Qed.

Lemma vconnectivity_le_card : vconnectivity <= #|G|.-1.
Proof.
apply/bigmax_leqP => i _.
by rewrite -ltnS (leq_trans (ltn_ord i)) // leqSpred.
Qed.

Lemma vconnectivity_lt_card : 0 < #|G| -> vconnectivity < #|G|.
Proof. by case/vconnectivity_kconnected. Qed.

Lemma vconnectivity_vseparator S : vseparator S -> vconnectivity <= #|S|.
Proof.
move=> sepS; have [x [y [xS _ _]]] := sepS.
have /vconnectivity_kconnected [_ ->] // : 0 < #|G|.
by apply/card_gt0P; exists x.
Qed.

(** ** Whitney's theorem (global version of Menger's theorem) *)

Lemma kconnected_independent k x y : k.-connected G -> x != y ->
  exists p : 'I_k -> IPath x y,
    forall i j, i != j -> independent (p i) (p j).
Proof.
move=> [ltkG sepG] xDy.
have [xy|xNy] := boolP (x -- y); last first.
  by apply: theta => // S /separates_vseparator; exact: sepG.
pose e : IPath x y := Build_IPath (irred_edge xy).
case: k ltkG sepG => [_ _|k ltkG sepG]; first by exists (fun=> e) => -[].
(* [x] and [y] are adjacent: remove the edge and apply [theta] *)
pose G' := del_edge x y.
have xNy' : ~~ @edge_rel G' x y by rewrite /edge_rel /= !eqxx andbF.
have sepG' S : separates (G := G') x y S -> k <= #|S|.
  move=> sepS; rewrite leqNgt; apply/negP => ltSk; have [xS yS _] := sepS.
  have /subsetPn [z _] : ~~ ([set: G] \subset x |: (y |: S)).
    apply: contraTN ltkG => /subset_leq_card; rewrite cardsT -leqNgt.
    move=> /leq_trans; apply; rewrite !cardsU1.
    by rewrite !inE (negbTE xDy) (negbTE xS) yS !add1n.
  rewrite !in_setU1 !negb_or => /and3P [zDx zDy zS].
  have yDx : y != x by rewrite eq_sym.
  case: (separates_split (G := G') zS sepS) => [sepxz|sepzy].
    move/sepG: (separates_vseparator
                  (del_edge_separates (set22 x y) xDy zDy sepxz)).
    by rewrite cardsU1 yS ltnS leqNgt ltSk.
  move/sepG: (separates_vseparator
                (del_edge_separates (set21 x y) zDx yDx sepzy)).
  by rewrite cardsU1 xS ltnS leqNgt ltSk.
have [p indp] := theta xNy' xDy sepG'.
have liftG (q : @IPath G' x y) : {q' : IPath x y | interior q' = interior q}.
  have Iq : irred (Build_Path (del_edge_lift_proof (valP (val q)))).
    by move: (valP q); rewrite !irredE !nodesE.
  by exists (Build_IPath Iq); apply/setP => u; rewrite !inE !mem_path !nodesE.
pose r i := if unlift ord_max i is Some j then sval (liftG (p j)) else e.
exists r => i j; rewrite /r /independent.
case: unliftP => [i'|] ->; case: unliftP => [j'|] -> //; rewrite ?eqxx //.
- rewrite (inj_eq (@lift_inj _ _)) => /indp.
  by rewrite (svalP (liftG _)) (svalP (liftG _)).
- by rewrite interior_edgep disjoint_sym disjoints0.
- by rewrite interior_edgep disjoints0.
Qed.

Lemma independent_kconnected k : k < #|G| ->
  (forall x y, x != y -> exists p : 'I_k -> IPath x y,
     forall i j, i != j -> independent (p i) (p j)) ->
  k.-connected G.
Proof.
move=> ltkG indG; split => // S [x [y sepS]]; have [xS yS hitS] := sepS.
have [p indp] := indG x y (separatesNeq sepS).
have /fin_all_exists [f fP] i : exists z, z \in interior (p i) :&: S.
  have [z zp zS] := hitS (p i); exists z; rewrite !inE zS zp !andbT.
  by apply/norP; split; [apply: contraNneq xS|apply: contraNneq yS] => <-.
have f_inj : injective f.
  move=> i j; apply: contra_eq => /indp /disjointP dis; apply/eqP => E.
  have /setIP [fi _] := fP i; have /setIP [fj _] := fP j.
  by apply: (dis (f i)); rewrite // E.
rewrite -[k]card_ord -cardsT -(card_imset _ f_inj).
apply/subset_leq_card/subsetP => _ /imsetP [i _ ->].
by have /setIP [] := fP i.
Qed.

Theorem Whitney k :
  k.-connected G <->
  k < #|G| /\ forall x y, x != y -> exists p : 'I_k -> IPath x y,
                forall i j, i != j -> independent (p i) (p j).
Proof.
split => [kG|[]]; last exact: independent_kconnected.
by case: (kG) => ltkG _; split => // x y; exact: kconnected_independent.
Qed.

End VConnectivity.

Notation "κ( G )" := (vconnectivity G) (format "κ( G )").

(** ** Edge connectivity *)

(** Deletion of a set of edges *)

Section DelEdgeset.
Variables (G : sgraph) (F : {set {set G}}).

Definition del_edgeset_rel := [rel x y : G | x -- y && ([set x; y] \notin F)].

Lemma del_edgeset_sym : symmetric del_edgeset_rel.
Proof. by move=> x y /=; rewrite sgP setUC. Qed.

Lemma del_edgeset_irrefl : irreflexive del_edgeset_rel.
Proof. by move=> x /=; rewrite sgP. Qed.

Definition del_edgeset := SGraph del_edgeset_sym del_edgeset_irrefl.

End DelEdgeset.

Section EConnectivity.
Variable G : sgraph.
Implicit Types (x y : G) (F : {set {set G}}).

(** An edge cut is a set of edges whose deletion disconnects [G] *)
Definition econnectivity := \big[minn/#|G|.-1]_(F : {set {set G}} |
  ~~ connectedb [set: del_edgeset F]) #|F|.

(** The edges at [x] form an edge cut of size [deg x] *)
Definition star x := [set [set x; y] | y in N(x)].

Lemma card_star x : #|star x| = deg x.
Proof.
rewrite /star /deg card_in_imset // => y z; rewrite !inE => xy xz E.
have /set2P [yx|//] : y \in [set x; z] by rewrite -E set22.
by rewrite yx sg_irrefl in xy.
Qed.

Lemma star_cut x : 1 < #|G| -> ~ connected [set: del_edgeset (star x)].
Proof.
move=> G1 /connectedTE conn.
have [z zDx] : exists z, z != x.
  have /card_gt1P [a [b [_ _ aDb]]] := G1.
  by case: (eqVneq a x) => [ax|]; [exists b; rewrite -ax eq_sym|exists a].
case/connectP: (conn x z) => -[/= _ zx|w s /= /andP [xw _] _].
  by rewrite zx eqxx in zDx.
by case/andP: xw => xw; rewrite (@imset_f _ _ (fun y => [set x; y])) ?inE.
Qed.

Lemma econnectivity_le_card : econnectivity <= #|G|.-1.
Proof.
rewrite /econnectivity; elim/big_rec: _ => // F m _ le_m.
by rewrite geq_min le_m orbT.
Qed.

Lemma econnectivity_cut F :
  ~ connected [set: del_edgeset F] -> econnectivity <= #|F|.
Proof. by move=> nF; apply: geq_bigminn; apply/connectedP. Qed.

Lemma econnectivity_witness : 1 < #|G| ->
  exists2 F : {set {set G}},
    ~ connected [set: del_edgeset F] & #|F| = econnectivity.
Proof.
move=> G1; have /card_gt0P [x _] : 0 < #|G| by apply: ltnW.
have Px : ~~ connectedb [set: del_edgeset (star x)].
  by apply/connectedP; exact: star_cut.
have lex : #|star x| <= #|G|.-1.
  by rewrite card_star -ltnS prednK ?deg_lt_card // ltnW.
have [F /connectedP nF E] := @eq_bigminn _
  (fun F : {set {set G}} => ~~ connectedb [set: del_edgeset F])
  (fun F => #|F|) _ _ Px lex.
by exists F; rewrite // /econnectivity E.
Qed.

Lemma econnectivity_le_mindeg : econnectivity <= δ(G).
Proof.
have [G1|leG1] := ltnP 1 #|G|.
  have [x ->] := eq_mindeg (ltnW G1).
  by rewrite -card_star; apply/econnectivity_cut/star_cut.
apply: leq_trans (econnectivity_le_card) _.
by rewrite -subn1 leq_subLR (leq_trans leG1) ?leq_addr.
Qed.

(** If deleting [F] disconnects [G] into [X] and [~: X], then either [G]
contains all edges between [X] and [~: X], or some [x \in X] and [y \notin
X] are not adjacent. In the latter case, choosing for each edge of [F] an
end distinct from [x] and [y] yields an [xy]-separator. *)
Lemma vconnectivity_cut F : ~ connected [set: del_edgeset F] -> κ(G) <= #|F|.
Proof.
move=> nconF; pose G' := del_edgeset F.
have : ~~ [forall x0 : G', forall y0 : G', connect (--) x0 y0].
  apply/negP => /forallP H; apply: nconF; apply: connectedTI => u v.
  by move/forallP: (H u).
case/forallPn => x0 /forallPn [y0 x0Ny0].
pose X : {set G} := [set z | connect (@sedge G') x0 z].
have x0X : x0 \in X by rewrite inE connect0.
have y0X : y0 \notin X by rewrite inE.
have crossF u v : u \in X -> v \notin X -> u -- v -> [set u; v] \in F.
  move=> uX vX uv; apply: contraNT vX => uvF; move: uX; rewrite !inE => uX.
  by apply: connect_trans uX (connect1 _); rewrite /= uv uvF.
pose P := [set p : G * G | [&& p.1 \in X, p.2 \notin X & p.1 -- p.2]].
have lePF : #|P| <= #|F|.
  rewrite -(@card_in_imset _ _ (fun p : G * G => [set p.1; p.2])).
    apply/subset_leq_card/subsetP => _ /imsetP [[u v] + ->].
    by rewrite inE => /and3P [uX vX uv]; exact: crossF.
  move=> [u v] [u' v']; rewrite !inE /=.
  move=> /and3P [uX vX _] /and3P [u'X v'X _] E.
  have /set2P [<-|uv'] : u \in [set u'; v'] by rewrite -E set21.
    have /set2P [vu|<-//] : v \in [set u'; v'] by rewrite -E set22.
    by move: vX; rewrite vu u'X.
  by move: v'X; rewrite -uv' uX.
have [allP|] :=
  boolP [forall p : G * G, (p.1 \in X) && (p.2 \notin X) ==> p.1 -- p.2].
  have /subset_leq_card : setX X (~: X) \subset P.
    apply/subsetP => -[u v]; rewrite in_setX in_setC [_ \in P]inE /= => uvX.
    by have := implyP (forallP allP (u, v)) uvX; case/andP: uvX => -> -> ->.
  rewrite cardsX => /leq_trans/(_ lePF); apply: leq_trans.
  apply: leq_trans (vconnectivity_le_card G) _; rewrite -(cardsC X).
  have X0 : 0 < #|X| by apply/card_gt0P; exists x0.
  have CX0 : 0 < #|~: X| by apply/card_gt0P; exists y0; rewrite inE.
  case: #|X| X0 => // a _; case: #|~: X| CX0 => // b _.
  by rewrite addSn /= mulSn mulnS [a + _]addnC leq_add2l leq_addr.
case/forallPn => -[x y]; rewrite negb_imply /= => /andP [/andP [xX yX] xNy].
pose f (p : G * G) := if p.1 == x then p.2 else p.1.
pose T := f @: P.
have xT : x \notin T.
  apply/imsetP => -[[u v]]; rewrite [_ \in P]inE /f /= => /and3P [uX vX uv].
  case: ifP => [_ xv|uDx xu]; first by rewrite -xv xX in vX.
  by rewrite xu eqxx in uDx.
have yT : y \notin T.
  apply/imsetP => -[[u v]]; rewrite [_ \in P]inE /f /= => /and3P [uX vX uv].
  case: ifP => [/eqP ux yv|_ yu]; first by rewrite -ux yv uv in xNy.
  by rewrite yu uX in yX.
have closedX u v : u \in X -> u \notin T -> v \notin T -> u -- v -> v \in X.
  move=> uX uT vT uv; apply: contraNT vT => vX.
  have uvP : (u, v) \in P by rewrite [_ \in P]inE /= uX vX uv.
  move: (imset_f f uvP); rewrite /f /=.
  by case: ifP => // _ uT'; rewrite uT' in uT.
have clX : closed (restrict [predC T] edge_rel) (mem X).
  move=> u v /= /andP [/andP [uT vT] uv]; apply/idP/idP => [uX|vX].
    exact: closedX uX uT vT uv.
  by apply: closedX vX vT uT _; rewrite sg_sym.
have sepT : separates x y T.
  apply/separatesP; apply: contraT => /separatesP /(separatesNE xT yT).
  by move=> /(closed_connect clX); rewrite (negbTE yX) xX.
apply: leq_trans (vconnectivity_vseparator (separates_vseparator sepT)) _.
exact: leq_trans (leq_imset_card _ _) lePF.
Qed.

Theorem vconnectivity_le_econnectivity : κ(G) <= econnectivity.
Proof.
have [G1|leG1] := ltnP 1 #|G|.
  by have [F /vconnectivity_cut le_F <-] := econnectivity_witness G1.
apply: leq_trans (vconnectivity_le_card G) _.
by rewrite -subn1 leq_subLR (leq_trans leG1) ?leq_addr.
Qed.

End EConnectivity.

Notation "λ( G )" := (econnectivity G) (format "λ( G )").

(** Whitney's inequalities *)
Corollary vconnectivity_econnectivity_mindeg (G : sgraph) :
  κ(G) <= λ(G) <= δ(G).
Proof.
by rewrite vconnectivity_le_econnectivity econnectivity_le_mindeg.
Qed.
