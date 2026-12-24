import Collide37
import Registration37
import Anchor37
import Uniform

noncomputable section
namespace PSI.Issue41
open Finset Collide37
open scoped Classical
variable {m d : ℕ} {I : Type} [Fintype I] [Nonempty I]

def syndrome (z : Seed m d) (a : Row m d) := Toe37.imageMap d a.1 z + a.2

lemma meetOf (z : Seed m d) (a b : Row m d) (h : syndrome z a = syndrome z b) :
    meet z a b := by
  unfold syndrome at h
  have lin : Toe37.imageMap d (a.1-b.1) z =
      Toe37.imageMap d a.1 z - Toe37.imageMap d b.1 z := by
    funext i
    simp [Toe37.imageMap,sub_mul,Finset.sum_sub_distrib]
  unfold meet
  rw [lin]
  exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

def heterogeneous (e : I → Row m d) (F : Finset I) : Prop :=
  ∃ i ∈ F, ∃ j ∈ F, e i ≠ e j

omit [Fintype I] [Nonempty I] in
theorem hetero (e : I → Row m d) (F : Finset I) (h : heterogeneous e F) :
    2 ≤ F.card ∧ ∀ i ∈ F, 1 ≤ Issue37.dist e F i := by
  obtain ⟨i,hi,j,hj,hne⟩ := h
  have neq : i ≠ j := fun z => hne (congrArg _ z)
  refine ⟨by
    have hs : ({i,j} : Finset I) ⊆ F := insert_subset hi (singleton_subset_iff.mpr hj)
    simpa [neq] using card_le_card hs,?_⟩
  intro t _
  apply card_pos.mpr
  by_cases v : e t = e i
  · exact ⟨j,mem_filter.mpr ⟨hj,by rwa [v]⟩⟩
  · exact ⟨i,mem_filter.mpr ⟨hi,v⟩⟩

/-- No requirement that the sender fixes F before seeing the seed. -/
theorem inconsistent (e : I → Row m d) (F : Seed m d → Finset I)
    (equal : ∀ z, ∀ i ∈ F z, ∀ j ∈ F z, syndrome z (e i) = syndrome z (e j)) :
    2^d * (∑ z, if heterogeneous e (F z) then 2^(F z).card else 0) ≤
      3 * 2^Fintype.card I * Fintype.card (Seed m d) := by
  let G := fun z => if heterogeneous e (F z) then F z else ∅
  have hg (z : Seed m d) : G z = ∅ ∨
      (2 ≤ (G z).card ∧ ∀ i ∈ G z, 1 ≤ Issue37.dist e (G z) i) := by
    unfold G
    split
    · next h => exact Or.inr (hetero e _ h)
    · exact Or.inl rfl
  have he (z : Seed m d) : G z ⊆ F z := by unfold G; split <;> simp
  have b := realSeeds e G hg (fun z i hi j hj =>
    meetOf z _ _ (equal z i (he z hi) j (he z hj)))
  have s (z : Seed m d) :
      (if heterogeneous e (F z) then 2^(F z).card else 0) =
        (if (G z).Nonempty then 2^(G z).card else 0 : ℕ) := by
    by_cases h : heterogeneous e (F z)
    · have u : (F z).Nonempty := by obtain ⟨i,hi,_⟩ := h; exact ⟨i,hi⟩
      simp [G,h,u]
    · simp [G,h]
  simp_rw [s]
  exact b

omit [Nonempty I] [Fintype I] in
theorem choices (F : Finset I) (ok : Finset (I → Bool))
    (forced : ∀ x ∈ ok, ∀ y ∈ ok, ∀ i ∉ F, x i = y i) : ok.card ≤ 2^F.card := by
  let r := fun (x : I → Bool) (i : ↥F) => x i
  have h : Set.InjOn r ↑ok := by
    intro x hx y hy he
    funext i
    by_cases hi : i ∈ F
    · exact congrFun he ⟨i,hi⟩
    · exact forced x hx y hy i hi
  have b := card_le_univ (ok.image r)
  rw [card_image_of_injOn h] at b
  simpa [Fintype.card_fun] using b

theorem rank (k s : ℕ) (F : Finset (Fin (k+s))) :
    2^s * (2^F.card * (Toe37.badSeeds (ZMod 2) k F).card) ≤
      2^(k+s) * 2^(k+s+k-1) := by
  have h := Toe37.weightedBad (K:=ZMod 2) k s F rfl
  rw [ZMod.card] at h
  have hl := Nat.mul_le_mul_left (2^F.card) h
  rw [mul_left_comm,← mul_assoc (2^F.card),← pow_add,
    Nat.add_sub_of_le (show F.card ≤ k+s by simpa using card_le_univ F)] at hl
  exact hl

set_option exponentiation.threshold 640 in
/-- Count accepted inconsistent or rank-deficient triples (G,x,D).
The two sets are added with multiplicity, so overlap is harmless. -/
theorem audit (e : Fin 208 → Row m 80) (F : Seed m 80 → Finset (Fin 208))
    (ok : Seed m 80 → Finset (Fin 208 → Bool))
    (forced : ∀ z, ∀ x ∈ ok z, ∀ y ∈ ok z, ∀ i ∉ F z, x i = y i)
    (equal : ∀ z, ∀ i ∈ F z, ∀ j ∈ F z, syndrome z (e i) = syndrome z (e j)) :
    2^80 * (∑ z, ((if heterogeneous e (F z) then (ok z).card else 0) * 2^335 +
        (ok z).card * (Toe37.badSeeds (ZMod 2) 128 (F z)).card)) ≤
      4 * 2^208 * Fintype.card (Seed m 80) * 2^335 := by
  have h (z) := choices (F z) (ok z) (forced z)
  have inc := inconsistent e F equal
  rw [Fintype.card_fin] at inc
  have h1 : 2^80 * (∑ z, if heterogeneous e (F z) then (ok z).card else 0) ≤
      3 * 2^208 * Fintype.card (Seed m 80) := by
    refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) inc
    intro z _
    split <;> simp [h z]
  have h2 (z) : 2^80 * ((ok z).card * (Toe37.badSeeds (ZMod 2) 128 (F z)).card) ≤
      2^208 * 2^335 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h z))).trans (rank 128 80 (F z))
  have b := sum_le_sum (s:=univ) (fun z _ => h2 z)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at b
  rw [sum_add_distrib,← sum_mul,mul_add,← mul_assoc]
  exact (add_le_add (Nat.mul_le_mul_right _ h1) b).trans (le_of_eq (by ring))

end PSI.Issue41
