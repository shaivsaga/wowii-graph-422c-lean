/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Released under the Apache 2.0 license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

/-!
# Written on the Wall II - Conjecture 422c

We refute WOWII Conjecture 422c (Graffiti.pc), which claimed that for every simple connected graph
$G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[A]) + 2 \left\lfloor \frac{\Delta(G[V - A])}{3} \right\rfloor,$$
where $i(G)$ is the independent domination number, $\alpha(H)$ is the independence number,
$A = \{v \in V(G) \mid 2 \deg(v) \le n\}$, and $\Delta(H)$ is the maximum degree of $H$.

Following Zixuan He's counterexample, we construct a 162-vertex connected graph as the complete
join of two copies of $K_9$ with 8 leaves attached to each clique vertex. Every vertex has degree
82 (leaves) or 97 (clique vertices), so $A = \emptyset$, $\alpha(G[A]) = 0$, $\Delta(G[V-A]) = 97$,
and the right-hand side is at most $0 + 2 \lfloor 97 / 3 \rfloor = 64$, whereas every independent
dominating set lies on a single side and has at least 65 vertices.

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
- Zixuan He, preprint: [doi:10.5281/zenodo.24670208](https://doi.org/10.5281/zenodo.24670208)
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

def IsIndepDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsIndepSet D ∧ G.IsDominating D

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture422c

open SimpleGraph

/-! ### Explicit 162-vertex counterexample -/

private abbrev Side := Fin 9 ⊕ (Fin 9 × Fin 8)
private abbrev V := Bool × Side

private def adjSide : Side → Side → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr (j, _) => i = j
  | .inr (i, _), .inl j => i = j
  | .inr _, .inr _ => False

private def adjV (u v : V) : Prop :=
  u.1 ≠ v.1 ∨ adjSide u.2 v.2

private instance : DecidableRel adjSide := fun a b => by
  cases a with
  | inl i => cases b with
    | inl j => exact inferInstanceAs (Decidable (i ≠ j))
    | inr p => exact inferInstanceAs (Decidable (i = p.1))
  | inr p => cases b with
    | inl j => exact inferInstanceAs (Decidable (p.1 = j))
    | inr _ => exact isFalse id

private instance : DecidableRel adjV := fun u v =>
  inferInstanceAs (Decidable (u.1 ≠ v.1 ∨ adjSide u.2 v.2))

private def G422 : SimpleGraph V where
  Adj := adjV
  symm := ⟨fun ⟨_, xu⟩ ⟨_, xv⟩ h => h.elim (Or.inl ∘ Ne.symm) fun h =>
    Or.inr (by cases xu <;> cases xv <;> simp_all [adjSide, eq_comm])⟩
  loopless := ⟨fun ⟨_, x⟩ h => h.elim (· rfl) (by cases x <;> simp [adjSide])⟩

private instance : DecidableRel G422.Adj := inferInstanceAs (DecidableRel adjV)

private lemma card_V : Fintype.card V = 162 := by simp [V, Side]

private lemma G422_connected : G422.Connected := by
  refine Connected.mk fun u v => ?_
  have to_true : ∀ x : Side, G422.Reachable (false, x) (true, .inl 0) := fun _ =>
    Adj.reachable (Or.inl (by simp))
  have to_hub : ∀ w : V, G422.Reachable w (true, .inl 0) := by
    rintro ⟨_ | _, x⟩
    · exact to_true x
    · exact (Adj.reachable (v := (false, .inl 0)) (Or.inl (by simp))).trans (to_true (.inl 0))
  exact (to_hub u).trans (to_hub v).symm

private lemma degree_eq (s : Bool) (x : Side) :
    G422.degree (s, x) = 81 + (Finset.univ.filter (adjSide x)).card := by
  have hnb : G422.neighborFinset (s, x) =
      ({!s} ×ˢ Finset.univ) ∪ ({s} ×ˢ (Finset.univ.filter (adjSide x))) := by
    ext ⟨t, y⟩
    rw [mem_neighborFinset]
    simp only [G422, adjV, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    cases s <;> cases t <;> simp
  rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint]
  · simp [Side]
  · rw [Finset.disjoint_left]
    rintro ⟨t, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    cases s <;> simp_all

private lemma degree_bounds (v : V) : 82 ≤ G422.degree v ∧ G422.degree v ≤ 97 := by
  rcases v with ⟨s, i | ⟨i, j⟩⟩
  · have h : Finset.univ.filter (adjSide (.inl i)) =
        (Finset.univ.erase i).image Sum.inl ∪
          Finset.univ.image (fun j : Fin 8 => Sum.inr (i, j)) := by
      ext (k | ⟨k, j⟩) <;> simp [adjSide, eq_comm]
    have hcard : (Finset.univ.filter (adjSide (.inl i))).card = 16 := by
      rw [h, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
        simp
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨_, _, h'⟩
        cases h'
    rw [degree_eq, hcard]; omega
  · have h : Finset.univ.filter (adjSide (.inr (i, j))) = {Sum.inl i} := by
      ext y; cases y <;> simp [adjSide, eq_comm]
    rw [degree_eq, h, Finset.card_singleton]; omega

private lemma maxDegree_induce_le (S : Set V) [Fintype S] [DecidableRel (G422.induce S).Adj] :
    (G422.induce S).maxDegree ≤ 97 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 97 fun v => ?_
  have hcard : (G422.induce S).degree v ≤ G422.degree v.1 := by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) (fun _ _ _ _ => Subtype.ext)
    rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
    exact hw
  exact hcard.trans (degree_bounds v.1).2

private def leafSet (s : Bool) (I : Finset (Fin 9)) : Finset V :=
  (I ×ˢ (Finset.univ : Finset (Fin 8))).image fun p => (s, .inr p)

private lemma card_leafSet (s : Bool) (I : Finset (Fin 9)) :
    (leafSet s I).card = 8 * I.card := by
  rw [leafSet, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
  simp [mul_comm]

private lemma mem_leafSet {s : Bool} {I : Finset (Fin 9)} {u : V} :
    u ∈ leafSet s I ↔ ∃ i ∈ I, ∃ j : Fin 8, u = (s, .inr (i, j)) := by
  simp [leafSet, Prod.exists, eq_comm]

private lemma D0_isNIndepDominatingSet :
    let D0 := insert (false, (Sum.inl 0 : Side)) (leafSet false (Finset.univ.erase 0))
    G422.IsNIndepDominatingSet D0.card D0 := by
  intro D0
  refine ⟨?_, ?_, rfl⟩
  · intro u hu v hv hne hadj
    rw [Finset.mem_coe, Finset.mem_insert, mem_leafSet] at hu hv
    rcases hu with rfl | ⟨i, hi, j, rfl⟩ <;> rcases hv with rfl | ⟨k, hk, l, rfl⟩
    · exact hne rfl
    · exact hadj.elim (· rfl) fun h => (Finset.mem_erase.mp hk).1 h.symm
    · exact hadj.elim (· rfl) fun h => (Finset.mem_erase.mp hi).1 h
    · exact hadj.elim (· rfl) id
  · rintro ⟨_ | _, x⟩
    · rcases x with i | ⟨i, j⟩
      · by_cases hi : i = 0
        · subst hi; exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        · exact Or.inr ⟨(false, .inl 0), Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Or.inr hi⟩
      · by_cases hi : i = 0
        · subst hi
          exact Or.inr ⟨(false, .inl 0), Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Or.inr rfl⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (mem_leafSet.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, j, rfl⟩)))
    · exact Or.inr ⟨(false, .inl 0), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        Or.inl (by simp)⟩

private lemma card_ge_65_of_isIndepDominating {D : Finset V}
    (hIndep : G422.IsIndepSet (D : Set V)) (hDom : G422.IsDominating (D : Set V)) :
    65 ≤ D.card := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ D := by
    rcases hDom (false, .inl 0) with h | ⟨w, hw, _⟩
    · exact ⟨(false, .inl 0), Finset.mem_coe.mp h⟩
    · exact ⟨w, Finset.mem_coe.mp hw⟩
  set s := v₀.1
  have hside : ∀ u ∈ D, u.1 = s := fun u hu => by
    by_contra hne
    exact hIndep (Finset.mem_coe.mpr hv₀) (Finset.mem_coe.mpr hu)
      (fun h => hne (congr_arg Prod.fst h.symm)) (Or.inl (Ne.symm hne))
  have hleaf_in : ∀ (i : Fin 9) (j : Fin 8), (s, .inl i) ∉ D → (s, .inr (i, j)) ∈ D := by
    intro i j hni
    rcases hDom (s, .inr (i, j)) with h | ⟨⟨t, y⟩, hw, hadj⟩
    · exact Finset.mem_coe.mp h
    · have hwD : (t, y) ∈ D := Finset.mem_coe.mp hw
      have hts : t = s := hside (t, y) hwD
      subst hts
      rcases hadj with h | h
      · exact (h rfl).elim
      · rcases y with k | ⟨k, l⟩
        · change i = k at h; subst h; exact (hni hwD).elim
        · exact h.elim
  by_cases hclq : ∃ i₀ : Fin 9, (s, .inl i₀) ∈ D
  · obtain ⟨i₀, hi₀⟩ := hclq
    let S : Finset V := insert (s, .inl i₀) (leafSet s (Finset.univ.erase i₀))
    have hsub : S ⊆ D := by
      intro u hu
      rw [Finset.mem_insert, mem_leafSet] at hu
      rcases hu with rfl | ⟨i, hi, j, rfl⟩
      · exact hi₀
      · have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        refine hleaf_in i j fun hiD => hIndep (Finset.mem_coe.mpr hi₀) (Finset.mem_coe.mpr hiD)
          (fun h => hne_i (Sum.inl.inj (Prod.mk.inj h).2).symm) (Or.inr (Ne.symm hne_i))
    have hnotmem : (s, (Sum.inl i₀ : Side)) ∉ leafSet s (Finset.univ.erase i₀) := by
      rw [mem_leafSet]; rintro ⟨_, _, _, h⟩; cases h
    have hcardS : S.card = 65 := by
      rw [Finset.card_insert_of_notMem hnotmem, card_leafSet]; simp
    exact hcardS ▸ Finset.card_le_card hsub
  · push Not at hclq
    have hsub : leafSet s Finset.univ ⊆ D := by
      intro u hu
      rcases mem_leafSet.mp hu with ⟨i, _, j, rfl⟩
      exact hleaf_in i j (hclq i)
    have hle : 72 ≤ D.card := by
      have h72 : (leafSet s Finset.univ).card = 72 := by rw [card_leafSet]; simp
      exact h72 ▸ Finset.card_le_card hsub
    omega

open scoped Classical in
/--
WOWII [Conjecture 422c](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[A]) + 2 \left\lfloor \frac{\Delta(G[V - A])}{3} \right\rfloor,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, $A$ is the set of vertices of degree at most
$n/2$, and $\Delta(H)$ is the maximum degree of $H$ ($0$ when $H$ has no vertices).

The claim is false: Zixuan He gave a counterexample on 162 vertices, the complete join of two
copies of $K_9$ with eight leaves attached to each clique vertex. Here $A$ is empty,
$\Delta(G) = 97$ and $i(G) = 65 > 64$.
-/
theorem conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      G.indepDominationNumber ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) := by
  intro h
  have hspec := h V G422 G422_connected (by rw [card_V]; omega)
  dsimp only at hspec
  set A : Finset V := Finset.univ.filter fun v => 2 * G422.degree v ≤ Fintype.card V
  have hA : A = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _
    have := (degree_bounds v).1
    rw [card_V]; omega
  have hEmpty : IsEmpty (↑A : Set V) := by rw [hA, Finset.coe_empty]; infer_instance
  have hindep : (G422.induce (↑A : Set V)).indepNum = 0 := by
    obtain ⟨s, hs⟩ := (G422.induce (↑A : Set V)).exists_isNIndepSet_indepNum
    rw [← hs.card_eq, Finset.eq_empty_of_isEmpty s, Finset.card_empty]
  have hmax : (G422.induce (↑Aᶜ : Set V)).maxDegree ≤ 97 := maxDegree_induce_le _
  have hdom : 65 ≤ G422.indepDominationNumber := by
    refine le_csInf ⟨_, _, D0_isNIndepDominatingSet⟩ ?_
    rintro n ⟨D, hD⟩
    exact hD.card_eq ▸ card_ge_65_of_isIndepDominating hD.isIndep hD.isDominating
  omega

end WrittenOnTheWallII.GraphConjecture422c
