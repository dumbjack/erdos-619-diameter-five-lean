/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 619 — Diameter-5 Upper Bound

Proof of `Erdos619.erdos_619.variants.h_five_le`: for every connected triangle-free graph $G$
on $n$ vertices, $h_5(G) \le (n - 1) / 2$ (Erdős, Gyárfás, and Ruszinkó, 1998).

## Proof Outline
1. For $n = 1$, $G$ already has diameter $0 \le 5$, so `minNewEdges 5 G = 0`.
2. For $n \ge 2$, take a maximal independent set $I \subseteq V$. Both $I$ and $I^c$ are
   nonempty dominating sets of $G$, so the smaller one gives a nonempty dominating set
   $S \subseteq V$ with $|S| \le \lfloor n / 2 \rfloor$.
3. By strong induction on $|S|$, for any finite triangle-free graph $G$ and nonempty
   $S \subseteq V$, there exists a triangle-free supergraph $H \ge G$ with
   `∀ u ∈ S, ∀ v ∈ S, H.edist u v ≤ 3` and `(H \ G).edgeSet.ncard ≤ S.card - 1`:
   pick $s_0 \in S$, greedily add edges $s_0 t$ for $t \in S \setminus \{s_0\}$ whenever the
   current distance is $\ge 3$ (which never creates a triangle), partition $S \setminus \{s_0\}$
   into $S_1$ (distance $\le 1$) and $S_2$ (distance $= 2$), and recurse on $S_2$.
4. Since $S$ dominates $G$ (hence $H$), every pair $u, v \in V$ satisfies
   `H.edist u v ≤ 1 + 3 + 1 = 5`, so `H.ediam ≤ 5`, and
   `minNewEdges 5 G ≤ |S| - 1 ≤ ⌊n / 2⌋ - 1 ≤ (n - 1) / 2`.
-/

@[expose] public section

open SimpleGraph

namespace Erdos619

/--
For a graph $G$, `minNewEdges r G` is the smallest number of edges that need to be added
to $G$ so that it has diameter at most $r$, while preserving the property of being
triangle-free. Erdős, Gyárfás and Ruszinkó denote this quantity by $h_r(G)$ in [EGR98].
-/
noncomputable def minNewEdges {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ H : SimpleGraph V,
    G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ r ∧ (H \ G).edgeSet.ncard = k}

section Helpers

private lemma edist_anti_of_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) (u v : V) :
    H.edist u v ≤ G.edist u v := by
  unfold SimpleGraph.edist
  refine le_iInf fun p => ?_
  calc
    ⨅ q : H.Walk u v, (q.length : ℕ∞) ≤ ((p.mapLe hle).length : ℕ∞) :=
      iInf_le (fun q : H.Walk u v => (q.length : ℕ∞)) (p.mapLe hle)
    _ = (p.length : ℕ∞) := by simp

private lemma adj_add_edge_iff {V : Type*} (H : SimpleGraph V) {a b x y : V} (hab : a ≠ b) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Adj x y ↔
      H.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h1 | h2, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩

private lemma cliqueFree_add_edge {V : Type*} {H : SimpleGraph V} (hH : H.CliqueFree 3)
    {a b : V} (hdist : (3 : ℕ∞) ≤ H.edist a b) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).CliqueFree 3 := by
  classical
  have hab : a ≠ b := by
    rintro rfl
    simp at hdist
  have hno_common : ∀ z : V, ¬ (H.Adj a z ∧ H.Adj b z) := by
    intro z ⟨haz, hbz⟩
    have h1 : H.edist a z ≤ 1 := SimpleGraph.edist_le (SimpleGraph.Walk.cons haz .nil)
    have h2 : H.edist z b ≤ 1 := SimpleGraph.edist_le (SimpleGraph.Walk.cons hbz.symm .nil)
    have h3 : H.edist a b ≤ H.edist a z + H.edist z b := SimpleGraph.edist_triangle
    have h4 : H.edist a b ≤ 2 := le_trans h3 (le_trans (add_le_add h1 h2) (by decide))
    have h5 : (3 : ℕ∞) ≤ 2 := le_trans hdist h4
    exact absurd h5 (by decide)
  intro t ht
  rcases ht with ⟨hclique, hcard⟩
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩
  subst ht_eq
  have hxy' := hclique (by simp : x ∈ ({x, y, z} : Finset V)) (by simp) hxy
  have hxz' := hclique (by simp : x ∈ ({x, y, z} : Finset V)) (by simp) hxz
  have hyz' := hclique (by simp : y ∈ ({x, y, z} : Finset V)) (by simp) hyz
  rw [adj_add_edge_iff H hab] at hxy' hxz' hyz'
  -- Helper: if two vertices of the triangle are {a, b}, the third is a common neighbor in H.
  have contra_of_eq : ∀ {u v w : V}, u = a → v = b → w ≠ a → w ≠ b →
      (H.Adj u w ∨ (u = a ∧ w = b) ∨ (u = b ∧ w = a)) →
      (H.Adj v w ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a)) → False := by
    rintro u v w rfl rfl hwa hwb (huw | ⟨_, rfl⟩ | ⟨h1, _⟩) (hvw | ⟨h2, _⟩ | ⟨_, rfl⟩)
    · exact hno_common w ⟨huw, hvw⟩
    · exact hab h2.symm
    · exact hwa rfl
    · exact hwb rfl
    · exact hwb rfl
    · exact hwb rfl
    · exact hab h1
    · exact hab h1
    · exact hab h1
  rcases hxy' with hxyH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hxz' with hxzH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hyz' with hyzH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine hH {x, y, z} ⟨?_, by rw [Finset.card_eq_three]; exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩
        intro u hu v hv huv
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact hxyH
        · exact hxzH
        · exact hxyH.symm
        · exact absurd rfl huv
        · exact hyzH
        · exact hxzH.symm
        · exact hyzH.symm
        · exact absurd rfl huv
      · exact hno_common x ⟨hxyH.symm, hxzH.symm⟩
      · exact hno_common x ⟨hxzH.symm, hxyH.symm⟩
    · exact contra_of_eq rfl rfl hxy.symm hyz (Or.inl hxyH) (by
        rcases hyz' with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩))
    · exact contra_of_eq rfl rfl hyz hxy.symm (by
        rcases hyz' with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)) (Or.inl hxyH)
  · exact contra_of_eq rfl rfl hxz.symm hyz.symm hxz' hyz'
  · exact contra_of_eq rfl rfl hyz.symm hxz.symm hyz' hxz'

private lemma ncard_sdiff_add_edge {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (a b : V) :
    ((H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) \ G).edgeSet.ncard ≤
      (H \ G).edgeSet.ncard + 1 := by
  have hsub : ((H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) \ G).edgeSet ⊆
      (H \ G).edgeSet ∪ {s(a, b)} := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_singleton_iff] at he ⊢
      rcases he with ⟨h1 | ⟨h2, _⟩, hnotG⟩
      · exact Or.inl ⟨h1, hnotG⟩
      · exact Or.inr h2
  calc
    ((H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) \ G).edgeSet.ncard
        ≤ ((H \ G).edgeSet ∪ {s(a, b)}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (H \ G).edgeSet.ncard + ({s(a, b)} : Set (Sym2 V)).ncard :=
          Set.ncard_union_le _ _
    _ = (H \ G).edgeSet.ncard + 1 := by simp

private lemma ncard_sdiff_trans {V : Type*} [Fintype V] {G H₁ H₂ : SimpleGraph V} :
    (H₂ \ G).edgeSet.ncard ≤ (H₁ \ G).edgeSet.ncard + (H₂ \ H₁).edgeSet.ncard := by
  have hsub : (H₂ \ G).edgeSet ⊆ (H₁ \ G).edgeSet ∪ (H₂ \ H₁).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, Set.mem_union] at he ⊢
      rcases he with ⟨h2, hnotG⟩
      by_cases h1 : H₁.Adj x y
      · exact Or.inl ⟨h1, hnotG⟩
      · exact Or.inr ⟨h2, h1⟩
  exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (Set.ncard_union_le _ _)

/-- Greedy star step: given a triangle-free graph `G`, a hub `s₀`, and a finite set `T`
not containing `s₀`, we can add edges incident to `s₀` without creating triangles so that
every `t ∈ T` has distance at most `2` from `s₀`, and the number of added edges is at most
the number of `t ∈ T` at distance at most `1` from `s₀`. -/
private lemma greedy_star_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (s₀ : V) (T : Finset V) (hs₀ : s₀ ∉ T) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ t ∈ T, H.edist s₀ t ≤ 2) ∧
      (H \ G).edgeSet.ncard ≤ (T.filter (fun t => H.edist s₀ t ≤ 1)).card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨G, le_rfl, hG, ?_, ?_⟩
    · intro t ht; simp at ht
    · simp
  | @insert t T htT ih =>
    have hs₀T : s₀ ∉ T := fun h => hs₀ (Finset.mem_insert_of_mem h)
    have hs₀t : s₀ ≠ t := fun h => hs₀ (h ▸ Finset.mem_insert_self t T)
    rcases ih hs₀T with ⟨H', hGH', hH'cf, hH'dist, hH'card⟩
    by_cases hfar : (3 : ℕ∞) ≤ H'.edist s₀ t
    · let H'' := H' ⊔ SimpleGraph.fromEdgeSet {s(s₀, t)}
      have hH'H'' : H' ≤ H'' := le_sup_left
      have hGH'' : G ≤ H'' := le_trans hGH' hH'H''
      have hH''cf : H''.CliqueFree 3 := cliqueFree_add_edge hH'cf hfar
      have hH''adj : H''.Adj s₀ t := (adj_add_edge_iff H' hs₀t).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hH''t : H''.edist s₀ t ≤ 1 := SimpleGraph.edist_le (SimpleGraph.Walk.cons hH''adj .nil)
      refine ⟨H'', hGH'', hH''cf, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact le_trans hH''t (by decide)
        · exact le_trans (edist_anti_of_le hH'H'' s₀ u) (hH'dist u huT)
      · have hsub_filt : insert t (T.filter (fun u => H'.edist s₀ u ≤ 1)) ⊆
            (insert t T).filter (fun u => H''.edist s₀ u ≤ 1) := by
          intro u hu
          rw [Finset.mem_filter]
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ⟨Finset.mem_insert_self u T, hH''t⟩
          · rw [Finset.mem_filter] at hu'
            exact ⟨Finset.mem_insert_of_mem hu'.1,
              le_trans (edist_anti_of_le hH'H'' s₀ u) hu'.2⟩
        have ht_not_filt : t ∉ T.filter (fun u => H'.edist s₀ u ≤ 1) :=
          fun h => htT (Finset.mem_filter.mp h).1
        have hcard_le : (T.filter (fun u => H'.edist s₀ u ≤ 1)).card + 1 ≤
            ((insert t T).filter (fun u => H''.edist s₀ u ≤ 1)).card := by
          rw [← Finset.card_insert_of_notMem ht_not_filt]
          exact Finset.card_le_card hsub_filt
        calc
          (H'' \ G).edgeSet.ncard ≤ (H' \ G).edgeSet.ncard + 1 :=
            ncard_sdiff_add_edge s₀ t
          _ ≤ (T.filter (fun u => H'.edist s₀ u ≤ 1)).card + 1 :=
            Nat.add_le_add_right hH'card 1
          _ ≤ ((insert t T).filter (fun u => H''.edist s₀ u ≤ 1)).card := hcard_le
    · have hle2 : H'.edist s₀ t ≤ 2 := by
        have hlt : H'.edist s₀ t < (3 : ℕ∞) := lt_of_not_ge hfar
        exact Order.le_of_lt_add_one hlt
      refine ⟨H', hGH', hH'cf, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact hle2
        · exact hH'dist u huT
      · have hsub_filt : T.filter (fun u => H'.edist s₀ u ≤ 1) ⊆
            (insert t T).filter (fun u => H'.edist s₀ u ≤ 1) := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
        exact le_trans hH'card (Finset.card_le_card hsub_filt)

/-- Diameter-3 subset closure: for any finite triangle-free graph `G` and nonempty subset
`S ⊆ V`, there is a triangle-free supergraph `H ≥ G` in which all pairs in `S` have
distance at most `3`, using at most `S.card - 1` new edges. -/
private lemma diam_three_subset {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (G : SimpleGraph V), G.CliqueFree 3 →
      ∀ (S : Finset V), S.card = k → S.Nonempty →
        ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
          (∀ u ∈ S, ∀ v ∈ S, H.edist u v ≤ 3) ∧
          (H \ G).edgeSet.ncard ≤ S.card - 1 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hG S hScard hSne
    rcases hSne with ⟨s₀, hs₀S⟩
    let T := S.erase s₀
    have hs₀T : s₀ ∉ T := Finset.notMem_erase s₀ S
    have hTcard : T.card = S.card - 1 := Finset.card_erase_of_mem hs₀S
    rcases greedy_star_step G hG s₀ T hs₀T with ⟨H₁, hGH₁, hH₁cf, hH₁dist, hH₁card⟩
    let S₁ := T.filter (fun t => H₁.edist s₀ t ≤ 1)
    let S₂ := T.filter (fun t => ¬ H₁.edist s₀ t ≤ 1)
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s₀, hs₀S⟩
    have hpart : S₁.card + S₂.card = T.card := Finset.card_filter_add_card_filter_not _
    by_cases hS₂ : S₂.Nonempty
    · have hS₂_lt : S₂.card < k := by
        have h1 : S₂.card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      rcases ih S₂.card hS₂_lt H₁ hH₁cf S₂ rfl hS₂ with ⟨H, hH₁H, hHcf, hHdiamS₂, hHcard⟩
      refine ⟨H, le_trans hGH₁ hH₁H, hHcf, ?_, ?_⟩
      · intro u hu v hv
        have hd : ∀ w ∈ S, H.edist s₀ w ≤ 2 := by
          intro w hw
          by_cases hw0 : w = s₀
          · subst hw0; simp
          · exact le_trans (edist_anti_of_le hH₁H s₀ w)
              (hH₁dist w (Finset.mem_erase.mpr ⟨hw0, hw⟩))
        have hd1 : ∀ w ∈ S, w ∉ S₂ → H.edist s₀ w ≤ 1 := by
          intro w hw hw2
          by_cases hw0 : w = s₀
          · subst hw0; simp
          · have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hw0, hw⟩
            have hle1 : H₁.edist s₀ w ≤ 1 := by
              by_contra hnot
              exact hw2 (Finset.mem_filter.mpr ⟨hwT, hnot⟩)
            exact le_trans (edist_anti_of_le hH₁H s₀ w) hle1
        by_cases hu2 : u ∈ S₂
        · by_cases hv2 : v ∈ S₂
          · exact hHdiamS₂ u hu2 v hv2
          · calc
              H.edist u v ≤ H.edist u s₀ + H.edist s₀ v := SimpleGraph.edist_triangle
              _ = H.edist s₀ u + H.edist s₀ v := by rw [SimpleGraph.edist_comm]
              _ ≤ 2 + 1 := add_le_add (hd u hu) (hd1 v hv hv2)
              _ = 3 := by norm_num
        · calc
            H.edist u v ≤ H.edist u s₀ + H.edist s₀ v := SimpleGraph.edist_triangle
            _ = H.edist s₀ u + H.edist s₀ v := by rw [SimpleGraph.edist_comm]
            _ ≤ 1 + 2 := add_le_add (hd1 u hu hu2) (hd v hv)
            _ = 3 := by norm_num
      · calc
          (H \ G).edgeSet.ncard
              ≤ (H₁ \ G).edgeSet.ncard + (H \ H₁).edgeSet.ncard := ncard_sdiff_trans
          _ ≤ S₁.card + (S₂.card - 1) := Nat.add_le_add hH₁card hHcard
          _ ≤ S₁.card + S₂.card := Nat.add_le_add_left (Nat.sub_le _ _) _
          _ = S.card - 1 := by omega
    · refine ⟨H₁, hGH₁, hH₁cf, ?_, ?_⟩
      · intro u hu v hv
        have hd1 : ∀ w ∈ S, H₁.edist s₀ w ≤ 1 := by
          intro w hw
          by_cases hw0 : w = s₀
          · subst hw0; simp
          · have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hw0, hw⟩
            by_contra hnot
            exact hS₂ ⟨w, Finset.mem_filter.mpr ⟨hwT, hnot⟩⟩
        calc
          H₁.edist u v ≤ H₁.edist u s₀ + H₁.edist s₀ v := SimpleGraph.edist_triangle
          _ = H₁.edist s₀ u + H₁.edist s₀ v := by rw [SimpleGraph.edist_comm]
          _ ≤ 1 + 1 := add_le_add (hd1 u hu) (hd1 v hv)
          _ ≤ 3 := by decide
      · calc
          (H₁ \ G).edgeSet.ncard ≤ S₁.card := hH₁card
          _ ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = S.card - 1 := hTcard

/-- Ore's theorem: every connected graph on `n ≥ 2` vertices has a nonempty dominating set
of size at most `n / 2`. -/
private lemma exists_small_dominating_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ Fintype.card V / 2 ∧
      ∀ v : V, ∃ s ∈ S, v = s ∨ G.Adj v s := by
  classical
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
  have hempty : (∅ : Finset V) ∈ indepSets := by simp [indepSets]
  rcases Finset.exists_max_image indepSets Finset.card ⟨∅, hempty⟩ with ⟨I, hI_mem, hI_max⟩
  have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := (Finset.mem_filter.mp hI_mem).2
  have hI_dom : ∀ v : V, ∃ s ∈ I, v = s ∨ G.Adj v s := by
    intro v
    by_cases hvI : v ∈ I
    · exact ⟨v, hvI, Or.inl rfl⟩
    · by_contra hno
      push Not at hno
      have hins : insert v I ∈ indepSets := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haI <;>
          rcases Finset.mem_insert.mp hb with rfl | hbI
        · exact G.loopless.irrefl _ hab
        · exact (hno b hbI).2 hab
        · exact (hno a haI).2 hab.symm
        · exact hI_indep a haI b hbI hab
      have hle := hI_max (insert v I) hins
      rw [Finset.card_insert_of_notMem hvI] at hle
      omega
  have hI_ne : I.Nonempty := by
    have : Nonempty V := hG.nonempty
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsing : ({v₀} : Finset V) ∈ indepSets := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb hab
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      exact G.loopless.irrefl _ hab
    have h1 : 1 ≤ I.card := by simpa using hI_max {v₀} hsing
    exact Finset.card_pos.mp (by omega)
  have hIc_dom : ∀ v : V, ∃ s ∈ Iᶜ, v = s ∨ G.Adj v s := by
    intro v
    by_cases hvI : v ∈ I
    · obtain ⟨w, hvw⟩ : ∃ w : V, v ≠ w := by
        by_contra hall
        push Not at hall
        have hsub : Subsingleton V := ⟨fun a b => by
          have ha : v = a := hall a
          have hb : v = b := hall b
          exact ha.symm.trans hb⟩
        have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨p⟩ := hG v w
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ hvu _ =>
        have huIc : u ∈ Iᶜ := by
          rw [Finset.mem_compl]
          intro huI
          exact hI_indep v hvI u huI hvu
        exact ⟨u, huIc, Or.inr hvu⟩
    · exact ⟨v, Finset.mem_compl.mpr hvI, Or.inl rfl⟩
  have hIc_ne : Iᶜ.Nonempty := by
    rcases hI_ne with ⟨v, hvI⟩
    rcases hIc_dom v with ⟨s, hsIc, _⟩
    exact ⟨s, hsIc⟩
  have hsum : I.card + Iᶜ.card = Fintype.card V := Finset.card_add_card_compl I
  by_cases hle : I.card ≤ Iᶜ.card
  · exact ⟨I, hI_ne, by omega, hI_dom⟩
  · exact ⟨Iᶜ, hIc_ne, by omega, hIc_dom⟩

end Helpers

/--
Erdős, Gyárfás and Ruszinkó [EGR98]: $h_5(G) \leq \frac{n-1}{2}$ for every connected
triangle-free graph $G$ on $n$ vertices.
-/
theorem erdos_619.variants.h_five_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
    (minNewEdges 5 G : ℝ) ≤ (Fintype.card V - 1) / 2 := by
  classical
  have : Nonempty V := hG.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  by_cases hn : Fintype.card V = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hn)
    have hdiam : G.ediam ≤ 5 := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      rw [Subsingleton.elim u v]
      simp
    have hmem : (0 : ℕ) ∈ {k | ∃ H : SimpleGraph V,
        G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 5 ∧ (H \ G).edgeSet.ncard = k} :=
      ⟨G, le_rfl, hG', hdiam, by simp⟩
    have hmin : minNewEdges 5 G ≤ 0 := Nat.sInf_le hmem
    have hmin0 : minNewEdges 5 G = 0 := Nat.eq_zero_of_le_zero hmin
    rw [hmin0, hn]
    norm_num
  · have hn2 : 2 ≤ Fintype.card V := by omega
    rcases exists_small_dominating_set G hG hn2 with ⟨S, hSne, hScard, hSdom⟩
    rcases diam_three_subset S.card G hG' S rfl hSne with ⟨H, hGH, hHcf, hHdiamS, hHcard⟩
    have hHdiam : H.ediam ≤ 5 := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      rcases hSdom u with ⟨s₁, hs₁S, rfl | hus₁⟩
      · rcases hSdom v with ⟨s₂, hs₂S, rfl | hvs₂⟩
        · exact le_trans (hHdiamS u hs₁S v hs₂S) (by decide)
        · calc
            H.edist u v ≤ H.edist u s₂ + H.edist s₂ v := SimpleGraph.edist_triangle
            _ ≤ 3 + 1 := add_le_add (hHdiamS u hs₁S s₂ hs₂S)
                (SimpleGraph.edist_le (SimpleGraph.Walk.cons (hGH hvs₂.symm) .nil))
            _ ≤ 5 := by decide
      · rcases hSdom v with ⟨s₂, hs₂S, rfl | hvs₂⟩
        · calc
            H.edist u v ≤ H.edist u s₁ + H.edist s₁ v := SimpleGraph.edist_triangle
            _ ≤ 1 + 3 := add_le_add
                (SimpleGraph.edist_le (SimpleGraph.Walk.cons (hGH hus₁) .nil))
                (hHdiamS s₁ hs₁S v hs₂S)
            _ ≤ 5 := by decide
        · calc
            H.edist u v ≤ H.edist u s₁ + H.edist s₁ v := SimpleGraph.edist_triangle
            _ ≤ H.edist u s₁ + (H.edist s₁ s₂ + H.edist s₂ v) :=
                add_le_add le_rfl SimpleGraph.edist_triangle
            _ ≤ 1 + (3 + 1) := add_le_add
                (SimpleGraph.edist_le (SimpleGraph.Walk.cons (hGH hus₁) .nil))
                (add_le_add (hHdiamS s₁ hs₁S s₂ hs₂S)
                  (SimpleGraph.edist_le (SimpleGraph.Walk.cons (hGH hvs₂.symm) .nil)))
            _ = 5 := by norm_num
    have hmem : (H \ G).edgeSet.ncard ∈ {k | ∃ H' : SimpleGraph V,
        G ≤ H' ∧ H'.CliqueFree 3 ∧ H'.ediam ≤ 5 ∧ (H' \ G).edgeSet.ncard = k} :=
      ⟨H, hGH, hHcf, hHdiam, rfl⟩
    have hmin : minNewEdges 5 G ≤ S.card - 1 := le_trans (Nat.sInf_le hmem) hHcard
    have hnat : 2 * minNewEdges 5 G + 1 ≤ Fintype.card V := by omega
    have hreal : (2 * minNewEdges 5 G + 1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat
    linarith

end Erdos619
