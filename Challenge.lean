import Init.Data.Nat.Basic
import Init.Data.List.Basic

namespace SheafEntropyChallenge

structure FiniteSet (α : Type) where
  elements : List α
  nodup : elements.Nodup

structure Graph (V : Type) where
  vertices : FiniteSet V
  edges : List (V × V)
  edges_subset : ∀ e ∈ edges, e.1 ∈ vertices.elements ∧ e.2 ∈ vertices.elements

structure Sheaf (V : Type) (G : Graph V) where
  rank : V → Nat
  rank_bound : ∀ v ∈ G.vertices.elements, rank v ≤ G.vertices.elements.length

noncomputable def sheafEntropy {V : Type} {G : Graph V} (S : Sheaf V G) : Nat :=
  List.sum (G.vertices.elements.map S.rank)

lemma sum_le_length_mul_max (l : List Nat) :
  l.sum ≤ l.length * (l.foldr Nat.max 0) :=
by
  induction' l with h t ih
  · simp
  · simp [List.sum_cons, List.length_cons, List.foldr]
    have hle : h ≤ h ⊔ t.foldr Nat.max 0 := by
      simp [Nat.le_sup_left]
    have tle : t.sum ≤ t.length * (h ⊔ t.foldr Nat.max 0) := by
      apply Nat.le_trans ih
      apply Nat.mul_le_mul_left _
      simp [Nat.le_sup_right]
    calc
      h + t.sum ≤ h + t.length * (h ⊔ t.foldr Nat.max 0) := Nat.add_le_add_left tle h
      _ ≤ 1 * (h ⊔ t.foldr Nat.max 0) + t.length * (h ⊔ t.foldr Nat.max 0) := by
        simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_right _ hle
      _ = (1 + t.length) * (h ⊔ t.foldr Nat.max 0) := by simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (t.length + 1) * (h ⊔ t.foldr Nat.max 0) := by simp [Nat.add_comm]
      _ = (h :: t).length * ((h :: t).foldr Nat.max 0) := by simp

theorem sheaf_entropy_spectral_bound {V : Type} {G : Graph V} (S : Sheaf V G) :
  ∃ (λ : Nat), sheafEntropy S ≤ λ * G.vertices.elements.length :=
by
  let ranks := G.vertices.elements.map S.rank
  have hsum : sheafEntropy S = ranks.sum := rfl
  have hlen : ranks.length = G.vertices.elements.length := by simp
  have hmax : ranks.foldr Nat.max 0 ≤ G.vertices.elements.length := by
    induction' G.vertices.elements with v vs ih generalizing S
    · simp
    · simp
      have hv := S.rank_bound v (by simp)
      apply Nat.sup_le
      · exact hv
      · apply ih
        intro w hw
        apply S.rank_bound w
        simp [hw]
  have hbound := sum_le_length_mul_max ranks
  refine ⟨ranks.foldr Nat.max 0, ?_⟩
  calc
    sheafEntropy S = ranks.sum := hsum
    _ ≤ ranks.length * (ranks.foldr Nat.max 0) := hbound
    _ = G.vertices.elements.length * (ranks.foldr Nat.max 0) := by simp [hlen]
    _ = (ranks.foldr Nat.max 0) * G.vertices.elements.length := Nat.mul_comm _ _

#print axioms sheaf_entropy_spectral_bound

end SheafEntropyChallenge