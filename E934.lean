module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset SimpleGraph

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`: there are edges `uv` and `wx` of `G`
such that every vertex of `{u, v}` is at graph distance at least `t` from every vertex of
`{w, x}`. We use the extended distance `SimpleGraph.edist`. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is the least `m` such that every graph with at least `m` edges and maximum degree at
most `d` contains two edges at distance at least `t`. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}


/-- Vertices: 3-subsets of a 7-element set. -/
abbrev Tri := { A : Finset (Fin 7) // A.card = 3 }

/-- The odd graph `KG(7,3)`: adjacency is disjointness. -/
def KG : SimpleGraph Tri where
  Adj A B := Disjoint A.1 B.1
  symm := ⟨fun A B h => h.symm⟩
  loopless := ⟨fun A h => by
    rw [disjoint_self] at h
    have h2 := A.2
    rw [h] at h2
    simp at h2⟩

@[simp] lemma KG_adj (A B : Tri) : KG.Adj A B ↔ Disjoint A.1 B.1 := Iff.rfl

instance : DecidableRel KG.Adj :=
  fun A B => decidable_of_iff (A.1 ∩ B.1 = ∅) Finset.disjoint_iff_inter_eq_empty.symm

instance : Fintype Tri := Subtype.fintype _

lemma cardV : Fintype.card Tri = 35 := by decide

lemma deg_le : ∀ v : Tri, KG.degree v ≤ 4 := by decide

lemma edge_card : KG.edgeFinset.card = 70 := by decide

lemma edgeSet_ncard : KG.edgeSet.ncard = 70 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, edge_card]

lemma neighborSet_ncard_le (v : Tri) : (KG.neighborSet v).ncard ≤ 4 := by
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset_def]
  exact deg_le v

/-! ### The distance-3 intersection lemma -/

lemma edist_ge_three_inter_card {P Q : Tri} (h : (3 : ℕ∞) ≤ KG.edist P Q) :
    (P.1 ∩ Q.1).card = 1 := by
  have hne : P ≠ Q := by
    rintro rfl
    rw [SimpleGraph.edist_self] at h
    exact absurd h (by decide)
  have hnd : ¬ Disjoint P.1 Q.1 := by
    intro hd
    have h1 : KG.edist P Q = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hd
    rw [h1] at h
    exact absurd h (by decide)
  have hnoE : ¬ ∃ E : Tri, Disjoint P.1 E.1 ∧ Disjoint Q.1 E.1 := by
    rintro ⟨E, hPE, hQE⟩
    have h1 : KG.edist P E = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hPE
    have h2 : KG.edist E Q = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hQE.symm
    have htri := KG.edist_triangle (u := P) (v := E) (w := Q)
    rw [h1, h2] at htri
    have hb : (3 : ℕ∞) ≤ 1 + 1 := le_trans h htri
    exact absurd hb (by decide)
  have hpos : 1 ≤ (P.1 ∩ Q.1).card := by
    rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
    exact Finset.card_pos.mpr hnd
  have hle : (P.1 ∩ Q.1).card ≤ 1 := by
    by_contra hc
    push Not at hc
    have h2 : 2 ≤ (P.1 ∩ Q.1).card := hc
    have hunion : (P.1 ∪ Q.1).card ≤ 4 := by
      have hcu := Finset.card_union_add_card_inter P.1 Q.1
      rw [P.2, Q.2] at hcu
      omega
    have hcomp : 3 ≤ (Finset.univ \ (P.1 ∪ Q.1)).card := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin]
      omega
    obtain ⟨E', hE', hEcard⟩ := Finset.exists_subset_card_eq hcomp
    refine hnoE ⟨⟨E', hEcard⟩, ?_, ?_⟩ <;>
      · rw [Finset.disjoint_left]
        intro a ha haE
        have ha' := hE' haE
        simp only [Finset.mem_sdiff, Finset.mem_union] at ha'
        tauto
  exact Nat.le_antisymm hle hpos

/-! ### No two edges at distance ≥ 3 -/

lemma not_far (u v w x : Tri) (huv : KG.Adj u v) (hwx : KG.Adj w x)
    (H : ∀ a ∈ ({u, v} : Set Tri), ∀ b ∈ ({w, x} : Set Tri), (3 : ℕ∞) ≤ KG.edist a b) :
    False := by
  have huw := edist_ge_three_inter_card (H u (by simp) w (by simp))
  have hux := edist_ge_three_inter_card (H u (by simp) x (by simp))
  have hvw := edist_ge_three_inter_card (H v (by simp) w (by simp))
  have hvx := edist_ge_three_inter_card (H v (by simp) x (by simp))
  have hCDcard : (w.1 ∪ x.1).card = 6 := by
    rw [Finset.card_union_of_disjoint hwx, w.2, x.2]
  have hcomp1 : (Finset.univ \ (w.1 ∪ x.1)).card = 1 := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin, hCDcard]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcomp1
  have disjPieces : ∀ A : Finset (Fin 7), Disjoint (A ∩ w.1) (A ∩ x.1) := by
    intro A
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_inter] at ha hb
    exact Finset.disjoint_left.mp hwx ha.2 hb.2
  have keyu : (u.1 ∩ (w.1 ∪ x.1)).card = 2 := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint (disjPieces u.1),
      huw, hux]
  have keyv : (v.1 ∩ (w.1 ∪ x.1)).card = 2 := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint (disjPieces v.1),
      hvw, hvx]
  have mem_of_key : ∀ A : Tri, (A.1 ∩ (w.1 ∪ x.1)).card = 2 → y ∈ A.1 := by
    intro A hA
    have hdecomp : A.1 = (A.1 ∩ (w.1 ∪ x.1)) ∪ (A.1 ∩ (Finset.univ \ (w.1 ∪ x.1))) := by
      conv_lhs => rw [← Finset.inter_univ A.1,
        ← Finset.union_sdiff_of_subset (Finset.subset_univ (w.1 ∪ x.1))]
      rw [Finset.inter_union_distrib_left]
    have hdisj : Disjoint (A.1 ∩ (w.1 ∪ x.1)) (A.1 ∩ (Finset.univ \ (w.1 ∪ x.1))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_inter] at ha hb
      rw [Finset.mem_sdiff] at hb
      exact hb.2.2 ha.2
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [← hdecomp, A.2, hA] at hcard
    have h1 : (A.1 ∩ (Finset.univ \ (w.1 ∪ x.1))).card = 1 := by omega
    rw [hy] at h1
    rw [Finset.card_eq_one] at h1
    obtain ⟨z, hz⟩ := h1
    have hzM : z ∈ A.1 ∩ ({y} : Finset (Fin 7)) := by
      rw [hz]; exact Finset.mem_singleton_self z
    rw [Finset.mem_inter, Finset.mem_singleton] at hzM
    exact hzM.2 ▸ hzM.1
  have hyu : y ∈ u.1 := mem_of_key u keyu
  have hyv : y ∈ v.1 := mem_of_key v keyv
  have hymem : y ∈ u.1 ∩ v.1 := Finset.mem_inter.mpr ⟨hyu, hyv⟩
  rw [KG_adj, Finset.disjoint_iff_inter_eq_empty] at huv
  rw [huv] at hymem
  exact Finset.notMem_empty y hymem


/-! ### Transport to `Fin 35` and the bound -/

noncomputable def eqv : Tri ≃ Fin 35 := Fintype.equivFinOfCardEq cardV

noncomputable def G35 : SimpleGraph (Fin 35) := KG.map eqv.toEmbedding

lemma G35_edge : G35.edgeSet.ncard = 70 := by
  unfold G35
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ eqv.toEmbedding.sym2Map.injective,
    edgeSet_ncard]

lemma G35_deg : ∀ v, (G35.neighborSet v).ncard ≤ 4 := by
  intro v
  obtain ⟨a, rfl⟩ := eqv.surjective v
  unfold G35
  have := SimpleGraph.neighborSet_map (G := KG) eqv.toEmbedding a
  simp only [Equiv.coe_toEmbedding] at this ⊢
  rw [this, Set.ncard_image_of_injective _ eqv.injective]
  exact neighborSet_ncard_le a

lemma G35_not_far : ¬ HasFarEdges G35 3 := by
  rintro ⟨u, v, w, x, huv, hwx, H⟩
  obtain ⟨a, rfl⟩ := eqv.surjective u
  obtain ⟨b, rfl⟩ := eqv.surjective v
  obtain ⟨c, rfl⟩ := eqv.surjective w
  obtain ⟨d, rfl⟩ := eqv.surjective x
  have hadj : ∀ p q : Tri, G35.Adj (eqv p) (eqv q) → KG.Adj p q := by
    intro p q hpq
    exact (SimpleGraph.map_adj_apply (f := eqv.toEmbedding)).1 hpq
  have key : ∀ p q : Tri, (3 : ℕ∞) ≤ G35.edist (eqv p) (eqv q) → (3 : ℕ∞) ≤ KG.edist p q := by
    intro p q hpq
    refine le_trans hpq ?_
    by_cases hr : KG.Reachable p q
    · obtain ⟨W, hW⟩ := hr.exists_walk_length_eq_edist
      rw [← hW]
      let f : KG →g G35 := ⟨eqv, fun {x y} hxy => (SimpleGraph.map_adj_apply (f := eqv.toEmbedding)).2 hxy⟩
      have := SimpleGraph.edist_le (W.map f)
      rw [SimpleGraph.Walk.length_map] at this
      exact this
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]; exact le_top
  refine not_far a b c d (hadj _ _ huv) (hadj _ _ hwx) ?_
  intro p hp q hq
  apply key
  apply H
  · rcases hp with rfl | hp
    · simp
    · simp at hp; subst hp; simp
  · rcases hq with rfl | hq
    · simp
    · simp at hq; subst hq; simp

lemma near2 {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (h : G.edist a b ≤ 2) :
    b = a ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b := by
  have hr : G.Reachable a b := by
    by_contra hn
    rw [SimpleGraph.edist_eq_top_of_not_reachable hn] at h
    exact absurd h (by simp)
  obtain ⟨W, hW⟩ := hr.exists_walk_length_eq_edist
  rw [← hW] at h
  have h2 : W.length ≤ 2 := by exact_mod_cast h
  cases W with
  | nil => exact Or.inl rfl
  | cons h1 p =>
    cases p with
    | nil => exact Or.inr (Or.inl h1)
    | cons h2' q =>
      cases q with
      | nil => exact Or.inr (Or.inr ⟨_, h1, h2'⟩)
      | cons h3 r => simp at h2

lemma nonempty_far (n : ℕ) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 4) (hm : 200 ≤ G.edgeSet.ncard) :
    HasFarEdges G 3 := by
  classical
  have hnb : ∀ x, (univ.filter (G.Adj x)).card ≤ 4 := by
    intro x
    have := hdeg x
    have e : (G.neighborSet x) = ↑(univ.filter (G.Adj x)) := by ext; simp
    rw [e, Set.ncard_coe_finset] at this
    exact this
  set nb : Fin n → Finset (Fin n) := fun x => univ.filter (G.Adj x) with hnbdef
  have hmem : ∀ x y, y ∈ nb x ↔ G.Adj x y := by intro x y; simp [hnbdef]
  let ball : Fin n → Finset (Fin n) := fun a => insert a (nb a ∪ (nb a).biUnion nb)
  have hball : ∀ a, (ball a).card ≤ 21 := by
    intro a
    have h1 : ((nb a).biUnion nb).card ≤ 16 := by
      refine (Finset.card_biUnion_le_card_mul _ _ 4 (fun x _ => hnb x)).trans ?_
      have : (nb a).card ≤ 4 := hnb a
      omega
    show (insert a (nb a ∪ (nb a).biUnion nb)).card ≤ 21
    have h2 := Finset.card_insert_le a (nb a ∪ (nb a).biUnion nb)
    have h3 := Finset.card_union_le (nb a) ((nb a).biUnion nb)
    have : (nb a).card ≤ 4 := hnb a
    omega
  -- an edge
  have hpos : G.edgeSet.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; omega
  obtain ⟨e, he⟩ := hpos
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
  have huv : G.Adj u v := he
  let B : Finset (Fin n) := ball u ∪ ball v
  have hB : B.card ≤ 42 := (Finset.card_union_le _ _).trans (by have := hball u; have := hball v; omega)
  let T : Finset (Sym2 (Fin n)) := B.biUnion fun x => (nb x).image (fun y => s(x, y))
  have hT : T.card ≤ 168 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 4 (fun x _ => ?_)).trans (by omega)
    exact (Finset.card_image_le).trans (hnb x)
  by_contra hcon
  have hsub : G.edgeSet ⊆ ↑T := by
    intro s hs
    obtain ⟨w, x, rfl⟩ : ∃ w x, s = s(w, x) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) s
    have hwx : G.Adj w x := hs
    by_contra hnot
    apply hcon
    refine ⟨u, v, w, x, huv, hwx, ?_⟩
    have hw : w ∈ B → s(w, x) ∈ T := fun hwB =>
      Finset.mem_biUnion.2 ⟨w, hwB, Finset.mem_image.2 ⟨x, (hmem w x).2 hwx, rfl⟩⟩
    have hx : x ∈ B → s(w, x) ∈ T := fun hxB =>
      Finset.mem_biUnion.2 ⟨x, hxB, Finset.mem_image.2 ⟨w, (hmem x w).2 hwx.symm, Sym2.eq_swap⟩⟩
    have hwB : w ∉ B := fun h => hnot (hw h)
    have hxB : x ∉ B := fun h => hnot (hx h)
    have inball : ∀ a, (a = u ∨ a = v) → ∀ b, G.edist a b ≤ 2 → b ∈ B := by
      intro a ha b hab
      have hbb : b ∈ ball a := by
        rcases near2 G a b hab with h | h | ⟨c, h1, h2⟩
        · subst h; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hmem a b).2 h))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨c, (hmem a c).2 h1, (hmem c b).2 h2⟩))
      rcases ha with rfl | rfl
      · exact Finset.mem_union_left _ hbb
      · exact Finset.mem_union_right _ hbb
    have far : ∀ a, (a = u ∨ a = v) → ∀ b, (b = w ∨ b = x) → (3 : ℕ∞) ≤ G.edist a b := by
      intro a ha b hb
      by_contra hlt
      have h2 : G.edist a b ≤ 2 := by
        have : G.edist a b < 3 := not_le.1 hlt
        first
          | exact ENat.lt_add_one_iff (by simp) |>.1 (by simpa using this)
          | (generalize G.edist a b = d at this ⊢
             induction d using ENat.recTopCoe with
             | top => simp at this
             | coe k => have : k < 3 := by exact_mod_cast this
                        exact_mod_cast (by omega : k ≤ 2))
      have := inball a ha b h2
      rcases hb with rfl | rfl
      · exact hwB this
      · exact hxB this
    intro a ha b hb
    exact far a (by simpa using ha) b (by simpa using hb)
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
  rw [Set.ncard_coe_finset] at this
  omega


theorem h_three_four_ge : 71 ≤ h 3 4 := by
  unfold h
  refine le_csInf ⟨200, ?_⟩ ?_
  · intro n G hd hm; exact nonempty_far n G hd hm
  intro m hm
  by_contra hlt
  have := hm 35 G35 G35_deg (by rw [G35_edge]; omega)
  exact G35_not_far this


/-- Kumar, Mohar and Pragada [KMP26, Lemma 3.1]: the odd graph `KG(7,3)` has 35 vertices, is
4-regular, has 70 edges, and any two of its edges are at distance less than 3. Hence
`h_3(4) ≥ 71`. -/
theorem kmp_h_three_four_aux : 71 ≤ h 3 4 := h_three_four_ge

end Erdos934
