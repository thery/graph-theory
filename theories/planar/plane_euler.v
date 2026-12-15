From mathcomp Require Import all_boot.
From fourcolor Require Import hypermap geometry jordan.
From GraphTheory Require Import edone preliminaries digraph sgraph.
From GraphTheory Require Import coloring degree degeneracy.
From GraphTheory Require Import hmap_ops embedding K4plane plane_minor.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Set Bullet Behavior "Strict Subproofs".

(** * Euler's Formula for Plane Graphs *)

(** For a plane embedding of a simple graph [G] in a hypermap without
parallel edges, Gonthier's Euler formula for planar hypermaps
([even_genusP] with genus 0) reads [#|G| + F = #|E(G)| + 2 * C]
([plane_Euler]), where [C] is the number of connected components of [G]
and [F] the number of face cycles of the hypermap. Each component has
its own outer face in the hypermap, so [F] is the number [F'] of faces
of a drawing of [G] in the plane plus [C - 1], and the formula is the
usual [#|G| + F' = #|E(G)| + 1 + C]. Every graph with a plane embedding
has one without parallel edges ([Euler_formula]).

Faces of arity 2 only occur for components consisting of a single edge
([face2]), and faces of arity 3 bound triangles ([face3_omega]). Counting
darts face by face then gives the classic edge bounds: a simple plane
graph with at least three vertices has at most [3 * #|G| - 6] edges
([plane_card_E]) and, if it has no triangle, at most [2 * #|G| - 4]
edges ([plane_card_E_triangle_free]). Hence it has a vertex of degree at
most 5 ([plane_mindeg]); since induced subgraphs without isolated
vertices are again plane, simple plane graphs are 5-degenerate
([plane_degenerate]) and 6-colourable ([plane_chi]). The bounds are
attained by ['K_4] and ['K_2,2]. *)

Section PlaneEuler.
Variables (G : sgraph) (g : plane_embedding G).

Local Notation D := (emb_map g).

Hypothesis simpleD : simple_hmap D.

Lemma plane_Euler :
  #|G| + fcard face D = #|E(G)| + (n_comp (--) G).*2.
Proof.
have embg := emb_embedding g.
have := even_genusP D.
rewrite /even_genus (eqP (emb_planar g)) /Euler_lhs /Euler_rhs.
rewrite (card_emb embg simpleD) (emb_n_comp embg) (emb_ncard embg).
rewrite (emb_ecard embg simpleD).
move: (n_comp _ _) (#|E(G)|) (#|G|) (fcard _ _) => c m n f.
by rewrite add0n -[m.*2]addnn addnA addnC => /addnI <-; rewrite addnC.
Qed.

(** A face of arity 2 bounds an isolated edge *)
Lemma face2 (x : D) : arity x = 2 ->
  [/\ face x = edge x, node x = x & node (edge x) = edge x].
Proof.
move=> ax2; have plainD := plane_emb_plain g.
have ffx : face (face x) = x by rewrite -[RHS](iter_face_arity x) ax2.
have nfx : node (face x) = edge x by rewrite -[x in RHS]faceK plain_eq.
have nx : node x = edge (face x).
  by rewrite -[in LHS]ffx -[face x in RHS]faceK plain_eq.
have fx : face x = edge x.
  apply/eqP; apply: contraT => fxNex.
  have cn : cnode (face x) (edge x) by rewrite -nfx fconnect1.
  have /negP[] := simpleD fxNex cn.
  by rewrite -nx (plain_eq plainD) cnodeC fconnect1.
by split; [|rewrite nx fx (plain_eq plainD)|rewrite -{1}fx nfx].
Qed.

Lemma gcomp_face2 (x z : D) : arity x = 2 -> gcomp x z -> z \in [:: x; edge x].
Proof.
move=> ax2; have [fx nx nex] := face2 ax2; have plainD := plane_emb_plain g.
have fex : face (edge x) = x by rewrite -fx -[RHS](iter_face_arity x) ax2.
have cl : closed glink (mem [:: x; edge x]).
  apply: (intro_closed (@glinkC D)) => u v.
  rewrite /glink /= !unfold_in /= !orbF.
  by move=> /or3P[]/eqP<- /pred2P[]->;
     rewrite ?fx ?nx ?nex ?fex ?(plain_eq plainD) eqxx ?orbT.
by move=> /(closed_connect cl) <-; rewrite !inE eqxx.
Qed.

Lemma n_comp_face2 :
  \sum_(x in froots (@face D)) (arity x == 2) <= n_comp glink D.
Proof.
pose P := [pred x : D | (x \in froots face) && (arity x == 2)].
have -> : \sum_(x in froots (@face D)) (arity x == 2) = #|P|.
  by rewrite -sum1_card big_mkcondr.
have rinj : {in P &, injective (root (@glink D))}.
  move=> x y /andP[rx ax2] /andP[ry _] /eqP.
  rewrite root_connect; last exact: glinkC.
  move/(gcomp_face2 (eqP ax2)); rewrite !inE => /pred2P[->//|yex].
  have [fx _ _] := face2 (eqP ax2).
  have cxy : cface x y by rewrite yex -fx fconnect1.
  rewrite -(eqP rx) -(eqP ry); apply/eqP.
  by rewrite root_connect //; apply/fconnect_sym/faceI.
rewrite -(card_in_imset rinj).
apply/subset_leq_card/subsetP => _ /imsetP[x _ ->].
by rewrite inE /= roots_root //; apply: glinkC.
Qed.

Lemma plane_card_edges a : 2 < #|G| ->
  (forall x : D, arity x != 2 -> a + 2 <= arity x) ->
  a * #|E(G)| + (a + 2).*2 <= (a + 2) * #|G|.
Proof.
move=> G3 arityD.
have embg := emb_embedding g; have plainD := plane_emb_plain g.
have E := plane_Euler.
set k := \sum_(x in froots (@face D)) (arity x == 2).
have kc : k <= n_comp (--) G by rewrite -(emb_n_comp embg) n_comp_face2.
have S : (a + 2) * fcard face D <= #|E(G)|.*2 + a * k.
  have -> : fcard face D = #|froots (@face D)|.
    by apply: eq_card => z; rewrite !inE andbT.
  rewrite -(card_emb embg simpleD) (sum_roots_order faceI) big_distrr.
  rewrite -big_split mulnC -sum_nat_const; apply: leq_sum => x _ /=.
  by case: eqP => [->|/eqP/arityD]; rewrite ?muln1 ?muln0 ?addn0 // addnC.
have DG : #|G| <= #|D| by rewrite -(emb_ncard embg); apply: max_card.
have c1 : 0 < n_comp (--) G.
  have /card_gt0P[d _] : 0 < #|D| by apply: leq_trans DG; apply: ltnW (ltnW G3).
  rewrite -(emb_n_comp embg); apply/card_gt0P; exists (root glink d).
  by rewrite inE /= roots_root //; apply: glinkC.
have c2 : 0 < k -> 1 < n_comp (--) G.
  pose P := [pred x in froots (@face D) | arity x == 2].
  have [x /andP[_ /eqP ax2] _|noP] := pickP P; last first.
    rewrite /k big1 // => x xr; have := noP x; rewrite /= xr.
    by case: eqP.
  have [y yN] : exists y : D, y \notin [:: x; edge x].
    apply/existsP; apply: contraTT G3; rewrite negb_exists -leqNgt.
    move=> /forallP yin; apply: leq_trans DG _.
    apply: leq_trans (card_size [:: x; edge x]).
    by apply/subset_leq_card/subsetP => y _; have := yin y; rewrite negbK.
  have rxy : root glink x != root glink y.
    rewrite root_connect; last exact: glinkC.
    by apply: contra yN; apply: gcomp_face2.
  rewrite -(emb_n_comp embg).
  apply: leq_trans (_ : 2 <= #|[set root glink x; root glink y]|) _.
    by rewrite cards2 rxy.
  apply/subset_leq_card/subsetP => r.
  by rewrite !inE => /pred2P[]->; rewrite roots_root //; apply: glinkC.
move: (n_comp _ _) (#|E(G)|) (#|G|) (fcard _ _) k E S kc c1 c2.
move=> c m n f {}k E S kc c1 c2.
have key : (a + 2).*2 + a * k <= (a + 2) * c.*2.
  case: (posnP k) => [->|/c2 c_gt1].
    by rewrite muln0 addn0 -doubleMr leq_double leq_pmulr.
  apply: leq_trans (_ : (a + 2).*2 + a * c <= _).
    by rewrite leq_add2l leq_mul2l kc orbT.
  case: c c_gt1 {kc c1 c2 E} => [|[|c]] // _.
  rewrite -doubleMr -[(_ * _).*2]addnn; apply: leq_add.
    by rewrite -mul2n mulnC leq_mul2l ltnS orbT.
  by rewrite leq_mul2r leq_addr orbT.
rewrite -(leq_add2r ((a + 2) * f)) -mulnDr E mulnDr.
apply: leq_trans (leq_add (leqnn _) S) _.
by rewrite mulnDl [2 * m]mul2n -!addnA leq_add2l addnCA leq_add2l.
Qed.

(** A face of arity 3 bounds a triangle *)
Lemma face3_omega (x : D) : arity x = 3 -> 2 < ω(G).
Proof.
move=> ax3; have := emb_face_cycle (emb_embedding g) x.
rewrite /orbit ax3 /= => /and4P[uv vw wu _].
move: (g x) (g (face x)) (g (face (face x))) uv vw wu => u v w uv vw wu.
rewrite -omegaT; apply: leq_trans (clique_bound (K := [set u; v; w]) _).
  rewrite -setUA cardsU1 cards2 !inE negb_or (sg_edgeNeq uv) (sg_edgeNeq vw).
  by rewrite eq_sym (sg_edgeNeq wu).
rewrite inE subsetT /=; apply/cliqueP => s t; rewrite !inE.
by do 2![move=> /orP[/orP[]|]/eqP->]; rewrite ?eqxx // => _; rewrite 1?sg_sym.
Qed.

End PlaneEuler.

(** Euler's formula for any simple plane graph *)
Corollary Euler_formula (G : sgraph) : inhabited (plane_embedding G) ->
  exists2 g : plane_embedding G, simple_hmap (emb_map g) &
    #|G| + fcard face (emb_map g) = #|E(G)| + (n_comp (--) G).*2.
Proof.
by move=> [/simple_embedding [g simpleD]]; exists g => //; apply: plane_Euler.
Qed.

(** ** Edge bounds *)

(** A simple plane graph with at least three vertices has at most
[3 * #|G| - 6] edges *)
Theorem plane_card_E (G : sgraph) :
  inhabited (plane_embedding G) -> 2 < #|G| -> #|E(G)| + 6 <= 3 * #|G|.
Proof.
move=> [/simple_embedding [g simpleD]] G3.
rewrite -[#|E(G)|]mul1n; apply: (plane_card_edges simpleD) G3 _ => x.
by rewrite add1n ltn_neqAle eq_sym => ->; rewrite plane_emb_arity2.
Qed.

(** ... and at most [2 * #|G| - 4] edges if it has no triangle *)
Theorem plane_card_E_triangle_free (G : sgraph) :
  inhabited (plane_embedding G) -> 2 < #|G| -> ω(G) <= 2 ->
  #|E(G)| + 4 <= 2 * #|G|.
Proof.
move=> [/simple_embedding [g simpleD]] G3 omegaG.
rewrite -(leq_pmul2l (_ : 0 < 2)) // mulnDr mulnA.
apply: (plane_card_edges simpleD) G3 _ => x x2.
rewrite ltn_neqAle eq_sym; apply/andP; split; last first.
  by rewrite ltn_neqAle eq_sym x2 plane_emb_arity2.
apply: contraTneq omegaG => ax3; rewrite -ltnNge; exact: face3_omega ax3.
Qed.

(** ** Degrees and colourings *)

(** Every simple plane graph has a vertex of degree at most 5 *)
Theorem plane_mindeg (G : sgraph) : inhabited (plane_embedding G) -> δ(G) <= 5.
Proof.
move=> gG; have [G2|G3] := leqP #|G| 2.
  apply: leq_trans (_ : #|G| <= 5); last exact: leq_trans G2 _.
  rewrite /mindeg; apply: (big_ind (fun n => n <= #|G|)) => //.
    by move=> m n; rewrite geq_min => ->.
  by move=> x _; apply/ltnW/deg_lt_card.
rewrite -ltnS -(ltn_pmul2r (leq_trans _ G3)) //.
apply: leq_ltn_trans (_ : δ(G) * #|G| <= 2 * #|E(G)|) _.
  rewrite -sum_deg mulnC -sum_nat_const.
  by apply: leq_sum => x _; exact: geq_mindeg.
rewrite -[6]/(2 * 3) -mulnA ltn_pmul2l //.
by apply: leq_trans (plane_card_E gG G3); rewrite -addn1 leq_add2l.
Qed.

(** Simple plane graphs are 5-degenerate *)
Theorem plane_degenerate (G : sgraph) (A : {set G}) :
  inhabited (plane_embedding G) -> A != set0 ->
  exists2 x, x \in A & #|N(x) :&: A| <= 5.
Proof.
move=> gG /set0Pn[a aA].
pose isolated x := (x \in A) && (N(x) :&: A == set0).
have [/existsP[x /andP[xA /eqP xN]]|isoN] := boolP [exists x, isolated x].
  by exists x; rewrite // xN cards0.
have nisoA : no_isolated (induced A).
  move=> x; have /set0Pn[y /setIP[xy yA]] : N(val x) :&: A != set0.
    apply: contraNN isoN => xN; apply/existsP; exists (val x).
    by rewrite /isolated xN (valP x).
  by exists (Sub y yA); rewrite induced_edge /= -in_opn.
have gA : inhabited (plane_embedding (induced A)).
  by case: gG => g; apply: subgraph_plane_embedding (induced_sub A) nisoA g.
have /eq_mindeg[x dx] : 0 < #|induced A| by apply/card_gt0P; exists (Sub a aA).
exists (val x); first exact: valP.
have -> : N(val x) :&: A = [set val y | y in N(x)].
  apply/setP => z; apply/setIP/imsetP => [[xz zA]|[y xy ->]].
    by exists (Sub z zA) => //; rewrite !inE induced_edge /= -in_opn.
  by split; [move: xy; rewrite !inE induced_edge|exact: valP].
rewrite card_imset; last exact: val_inj.
by rewrite -/(deg x) -dx; apply: plane_mindeg.
Qed.

(** Simple plane graphs are 6-colourable *)
Theorem plane_chi (G : sgraph) : inhabited (plane_embedding G) -> χ(G) <= 6.
Proof.
move=> gG; rewrite -chiT.
by apply: degenerate_chi => A _; apply: plane_degenerate.
Qed.

(** ** Examples *)

(** ['K_4] has 4 faces *)
Remark Euler_K4 :
  exists2 g : plane_embedding ('K_4), simple_hmap (emb_map g) &
    fcard face (emb_map g) = 4.
Proof.
have [g simpleD] := simple_embedding K4_plane_emb.
exists g => //; apply/eqP; rewrite -(eqn_add2l 4).
by have := plane_Euler simpleD; rewrite card_ord card_edge_Kn n_comp_Kn => ->.
Qed.

(** ['K_4] attains the bound of [plane_card_E] *)
Remark plane_card_E_K4 : #|E('K_4)| + 6 = 3 * #|'K_4|.
Proof.
apply/eqP; rewrite eqn_leq plane_card_E ?card_ord ?card_edge_Kn //.
exact: (inhabits K4_plane_emb).
Qed.

(** Complete bipartite graphs have no triangle *)
Lemma omega_Knm n m : ω('K_n,m) <= 2.
Proof.
rewrite -omegaT; case: omegaP => K /maxclique_clique clK.
rewrite leqNgt; apply/negP => /card_gt2P[x [y [z [[xK yK zK] [xy yz zx]]]]].
move: (clK _ _ xK yK xy) (clK _ _ yK zK yz) (clK _ _ zK xK zx).
by case: x y z {xK yK zK xy yz zx} => [?|?] [?|?] [?|?].
Qed.

(** ['K_2,2] attains the bound of [plane_card_E_triangle_free] *)
Remark plane_card_E_K22 : #|E('K_2,2)| + 4 = 2 * #|'K_2,2|.
Proof.
have cK : #|'K_2,2| = 4 by rewrite card_sum !card_ord.
apply/eqP; rewrite eqn_leq plane_card_E_triangle_free ?omega_Knm ?cK //.
  by rewrite card_edge_Knm.
by apply: small_planar; rewrite ?cK //; apply: no_isolated_Knm.
Qed.

(** The degree and colouring bounds apply to ['K_4] *)
Remark plane_K4 : [/\ δ('K_4) <= 5, χ('K_4) <= 6 &
  (forall A : {set 'K_4}, A != set0 ->
     exists2 x, x \in A & #|N(x) :&: A| <= 5)].
Proof.
have gK := inhabits K4_plane_emb.
split; [exact: plane_mindeg|exact: plane_chi|].
by move=> A; apply: plane_degenerate.
Qed.
