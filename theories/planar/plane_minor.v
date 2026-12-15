From mathcomp Require Import all_boot.
From fourcolor Require Import hypermap geometry walkup.
From GraphTheory Require Import edone preliminaries digraph sgraph.
From GraphTheory Require Import minor smerge.
From GraphTheory Require Import hmap_ops embedding wagner.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Minors of Plane Graphs and the Converse of Wagner's Theorem *)

(** We show that the class of graphs having a plane embedding is
closed under taking minors (without isolated vertices, which plane
embeddings cannot represent). On hypermaps, contracting an edge [x -- y]
is done in two steps: the node cycles of [x] and [y] are merged along
the face on the left of the edge ([merge], which preserves the genus),
which turns the edge into a loop, and the loop is then deleted by two
Walkup transformations (which do not increase the genus). Together with
[K5nonplanar] and [K33nonplanar], this yields the converse of Wagner's
theorem and hence the characterisation of the graphs having a plane
embedding as the graphs with neither a ['K_5] nor a ['K_3,3] minor. *)

(** ** Deleting an edge of a plain hypermap *)

Section DeleteEdge.
Variables (D : hypermap) (plainD : plain D) (x : D).

Local Notation "'@cnode[' G ]" := (fconnect (@node G))
  (at level 1, format "'@cnode[' G ]").

Let exDx : edge x != x. Proof. by rewrite plain_neq. Qed.

(** The darts [x] and [edge x] are removed by two Walkup transformations *)
Definition hdel_edge := @WalkupE (WalkupF x) (Sub (edge x) exDx).

Local Notation D' := hdel_edge.

Lemma genus_hdel_edge : genus D' <= genus D.
Proof. exact: leq_trans (le_genus_WalkupE _) (le_genus_WalkupF _). Qed.

Lemma hdel_edge_proof (z : D) (zDx : z != x) (zDex : z != edge x) :
  (Sub z zDx : WalkupF x) != Sub (edge x) exDx.
Proof. by rewrite -val_eqE. Qed.

Definition hdel_edge_dart (z : D) (zDx : z != x) (zDex : z != edge x) : D' :=
  Sub (Sub z zDx) (hdel_edge_proof zDx zDex).

Lemma hdel_edge_dartK (z : D) (zDx : z != x) (zDex : z != edge x) :
  val (val (hdel_edge_dart zDx zDex)) = z.
Proof. by []. Qed.

Lemma hdel_edge_val (u : D') : val (val u) != x /\ val (val u) != edge x.
Proof. by case: u => [[u uDx] uDex]. Qed.

Lemma hdel_edgeE (u : D') : val (val (edge u)) = @edge D (val (val u)).
Proof.
have plain_eq := plain_eq plainD.
rewrite /= ![sval (if _ then _ else _)]fun_if /= -!val_eqE /=.
rewrite !plain_eq !eqxx ifF // -(inj_eq edgeI) plain_eq.
by case: (hdel_edge_val u) => _ /negbTE.
Qed.

Lemma plain_hdel_edge : plain D'.
Proof.
apply/plainP => u _; split.
- by do 2 apply: val_inj; rewrite !hdel_edgeE plain_eq.
- by rewrite -!val_eqE /= -!/(val (val _)) hdel_edgeE plain_neq.
Qed.

Lemma cnode_hdel_edge (u v : D') :
  cnode u v = @cnode[D] (val (val u)) (val (val v)).
Proof. by rewrite !walkup.fconnect_skip. Qed.

End DeleteEdge.

(** ** Projecting a graph onto [smerge2 G x y] *)

Section SMerge2Proj.
Variables (G : sgraph) (x y : G) (xDy : x != y).
Local Notation G' := (smerge2 G x y).

(** [smerge2_proj] maps [y] to [x] and every other vertex to itself *)
Definition smerge2_proj (z : G) : G' := insubd (Sub x xDy : G') z.

Lemma smerge2_projE z : val (smerge2_proj z) = if z == y then x else z.
Proof. by rewrite val_insubd; case: eqVneq. Qed.

Lemma smerge2_projK (u : G') : smerge2_proj (val u) = u.
Proof. exact: valKd. Qed.

Lemma smerge2_proj_eq a b :
  (smerge2_proj a == smerge2_proj b) =
  (a == b) || (a \in [set x; y]) && (b \in [set x; y]).
Proof.
rewrite -val_eqE !smerge2_projE !inE.
case: (eqVneq a y) => [->|aDy]; case: (eqVneq b y) => [->|bDy] //=.
- by rewrite !eqxx.
- by rewrite (negbTE aDy) !orbF orbT andbT.
- by case: (eqVneq a x) => [->|aDx] /=; rewrite ?orbF 1?eq_sym ?orbb ?andbF.
Qed.

Lemma smerge2_proj_hom : hom_s smerge2_proj.
Proof.
move=> a b ab; rewrite -val_eqE /edge_rel/= !smerge2_projE.
case: (eqVneq a y) ab => [->|aDy] ab.
  have bDy : b != y by rewrite eq_sym (sg_edgeNeq ab).
  rewrite (negbTE bDy) eqxx /= => xDb.
  by rewrite eq_sym xDb [b -- y]sg_sym ab orbT.
case: (eqVneq b y) ab => [->|bDy] ab /=.
  by rewrite eqxx /= => ->; rewrite ab orbT.
move=> _; exact: (@smerge2_edge G x y (Sub a aDy) (Sub b bDy) ab).
Qed.

Lemma smerge2_proj_edge (u v : G') : u -- v ->
  exists a b, [/\ smerge2_proj a = u, smerge2_proj b = v & a -- b].
Proof.
have projx (w : G') : val w = x -> smerge2_proj x = w /\ smerge2_proj y = w.
  by move=> wx; split; apply: val_inj; rewrite smerge2_projE ?if_same ?eqxx.
rewrite /edge_rel/=.
case: (eqVneq (val u) x) => [ux|uDx]; case: (eqVneq (val v) x) => [vx|vDx] /=.
- by rewrite ux vx sgP.
- have [hx hy] := projx u ux.
  case/orP => vxy; [exists x|exists y]; exists (val v).
  all: by rewrite ?hx ?hy smerge2_projK sg_sym.
- have [hx hy] := projx v vx.
  case/orP => uxy; [exists (val u), x|exists (val u), y].
  all: by rewrite ?hx ?hy smerge2_projK.
- by move=> uv; exists (val u), (val v); rewrite !smerge2_projK.
Qed.

End SMerge2Proj.

(** ** Contracting an edge of an embedded graph *)

Lemma emb_dart (G : sgraph) (D : hypermap) (g : D -> G) (u v : G) :
  embedding g -> u -- v -> exists z, g z = u /\ g (edge z) = v.
Proof.
move=> emb_g uv.
have [du gdu] := codomP (emb_surj emb_g u).
have [dv gdv] := codomP (emb_surj emb_g v).
move: uv; rewrite gdu gdv -(emb_edge emb_g) => /exists_inP[z].
by rewrite !inE !(emb_vertex emb_g) => /eqP-> /eqP->; exists z.
Qed.

Lemma emb_no_isolated (G : sgraph) (D : hypermap) (g : D -> G) :
  embedding g -> no_isolated G.
Proof.
move=> emb_g u; have [z ->] := codomP (emb_surj emb_g u).
by exists (g (edge z)); rewrite -(emb_edge emb_g) adjn_edge.
Qed.

Section ContractEdge.
Variables (G : sgraph) (D : hypermap) (g : D -> G) (x y : G).
Hypotheses (emb_g : embedding g) (simpleD : simple_hmap D) (xy : x -- y).
Hypothesis no_isoG' : no_isolated (smerge2 G x y).

(** [d] is the unique dart from [x] to [y] *)
Variables (d : D) (gd : g d = x) (ged : g (edge d) = y).

Let xDy : x != y. Proof. by rewrite (sg_edgeNeq xy). Qed.
Let G' := smerge2 G x y.
Local Notation h := (smerge2_proj xDy).
Let plainD : plain D. Proof. exact: emb_plain emb_g. Qed.

(** The node cycles of [x] and [y] are merged along the face of [edge d] *)
Let M := merge D (edge d) (finv node d).

Let plainM : plain M. Proof. exact: plainD. Qed.

Let g_finv : g (finv node d) = x.
Proof.
by apply/eqP; rewrite -gd -(emb_vertex emb_g) cnode1 (f_finv nodeI) connect0.
Qed.

Let n_ed_fd : ~~ cnode (edge d) (finv node d).
Proof. by rewrite (emb_vertex emb_g) ged g_finv eq_sym. Qed.

Let genusM : genus M = genus D.
Proof.
apply: genus_mergeX; rewrite (negbTE n_ed_fd) /=.
by apply: connect1; rewrite /= plain_face // plain_eq.
Qed.

Let cnodeM (u v : M) : cnode u v = (h (g u) == h (g v)).
Proof.
rewrite cnode_merge // !(emb_vertex emb_g) ged g_finv smerge2_proj_eq !inE.
move: (g u) (g v) => p q.
case: (eqVneq p x) => [->|pDx]; case: (eqVneq q x) => [->|qDx].
all: rewrite /= ?andbT ?andbF ?orbF //.
by rewrite orb_idr // => /andP[/eqP-> /eqP->].
Qed.

Let dartxy z : g z = x -> g (edge z) = y -> z = d.
Proof.
move=> gz gez; apply/eqP; apply: contraT => zDd.
have := simpleD zDd.
by rewrite !(emb_vertex emb_g) gz gd gez ged !eqxx => /(_ isT).
Qed.

Let proj_dart z : h (g z) != h (g (edge z)) -> z != d /\ z != edge d.
Proof.
have hxy : h x = h y by apply/eqP; rewrite smerge2_proj_eq !inE !eqxx orbT.
move=> hzN; split; apply: contraNneq hzN => ->.
  by rewrite gd ged hxy.
by rewrite (plain_eq plainD) gd ged hxy.
Qed.

Let dart_proj z : z != d -> z != edge d -> h (g z) != h (g (edge z)).
Proof.
move=> zDd zDed; rewrite smerge2_proj_eq.
have gzez : g z -- g (edge z) by rewrite -(emb_edge emb_g) adjn_edge.
rewrite (sg_edgeNeq gzez) /= !inE.
apply/negP => /andP[] /orP[] /eqP gz /orP[] /eqP gez.
- by move: gzez; rewrite gz gez sgP.
- by move: zDd; rewrite (dartxy gz gez) eqxx.
- have edz : edge z = d by apply: dartxy; rewrite ?(plain_eq plainD).
  by move: zDed; rewrite -edz (plain_eq plainD) eqxx.
- by move: gzez; rewrite gz gez sgP.
Qed.

(** The loop [d] of [M] is then deleted *)
Let D' := hdel_edge plainM d.

Let contract_emb (u : D') : G' := h (g (val (val u))).

Let contract_emb_embedding : embedding contract_emb.
Proof.
have lift z : z != d -> z != edge d -> h (g z) \in codom contract_emb.
  by move=> zDd zDed; apply/codomP; exists (hdel_edge_dart plainM zDd zDed).
split; first exact: plain_hdel_edge.
- move=> w; have [wx|wDx] := eqVneq (val w) x.
    have [w' ww'] := no_isoG' w.
    have [p [q [hp hq pq]]] := smerge2_proj_edge xDy ww'.
    have [z [gz gez]] := emb_dart emb_g pq.
    have [zDd zDed] : z != d /\ z != edge d.
      by apply: proj_dart; rewrite gz gez hp hq (sg_edgeNeq ww').
    by rewrite -hp -gz; apply: lift.
  have [z gz] := codomP (emb_surj emb_g (val w)).
  rewrite -(smerge2_projK xDy w) gz; apply: lift.
    by apply: contra_neq wDx => zd; rewrite gz zd gd.
  by apply: contra_neq (valP w) => zed; rewrite gz zed ged.
- by move=> u v; rewrite cnode_hdel_edge cnodeM.
- move=> u v; apply/exists_inP/idP => [[z]|uv].
    rewrite !inE !cnode_hdel_edge !cnodeM => /eqP hu /eqP hv.
    rewrite /contract_emb hu hv hdel_edgeE.
    apply: smerge2_proj_hom; first by rewrite -(emb_edge emb_g) adjn_edge.
    by case: (hdel_edge_val z) => zDd zDed; apply: dart_proj.
  have [p [q [hp hq pq]]] := smerge2_proj_edge xDy uv.
  have [z [gz gez]] := emb_dart emb_g pq.
  have [zDd zDed] : z != d /\ z != edge d.
    by apply: proj_dart; rewrite gz gez hp hq (sg_edgeNeq uv).
  exists (hdel_edge_dart plainM zDd zDed).
    by rewrite inE cnode_hdel_edge cnodeM /= gz hp.
  by rewrite inE cnode_hdel_edge hdel_edgeE cnodeM /= gez hq.
Qed.

Lemma contract_embedding_simple :
  exists (D' : hypermap) (g' : D' -> G'), embedding g' /\ genus D' <= genus D.
Proof.
exists D', contract_emb; split; first exact: contract_emb_embedding.
by rewrite -genusM; apply: genus_hdel_edge.
Qed.

End ContractEdge.

(** Contracting an edge preserves embeddings and does not increase the
genus, provided the contracted edge is not an isolated edge *)
Lemma contract_embedding (G : sgraph) (D : hypermap) (g : D -> G) (x y : G) :
  embedding g -> x -- y -> no_isolated (smerge2 G x y) ->
  exists (D' : hypermap) (g' : D' -> smerge2 G x y),
    embedding g' /\ genus D' <= genus D.
Proof.
move=> emb_g xy no_isoG'.
have [D1 [g1 [simpleD1 emb_g1 leD1]]] := remove_parallel emb_g.
have [d [gd ged]] := emb_dart emb_g1 xy.
have [D2 [g2 [emb_g2 leD2]]] := contract_embedding_simple emb_g1 simpleD1 xy
  no_isoG' gd ged.
by exists D2, g2; split; last exact: leq_trans leD1.
Qed.
