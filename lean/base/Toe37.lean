import Mathlib

/- Linear hashing used in both G and left multiplication by D.
   Indices are zero-based; equal-sum diagonals match the wire code. -/
namespace Toe37
open Finset Matrix
variable {K : Type} [Field K] {m d : ℕ}

def addr (i : Fin d) (j : Fin m) : Fin (d+m-1) :=
  ⟨i.val+j.val,by omega⟩

def imageMap (d : ℕ) (v : Fin m → K) :
    (Fin (d+m-1) → K) →+ (Fin d → K) where
  toFun z i := ∑ j, v j * z (addr i j)
  map_zero' := by ext i; simp
  map_add' := by intro z w; ext i; simp [mul_add,sum_add_distrib]

def minor (d : ℕ) (v : Fin m → K) (p : Fin m) : Matrix (Fin d) (Fin d) K :=
  fun i j => ∑ a, if addr i a = addr j p then v a else 0

theorem invertibleMinor (v : Fin m → K) (p : Fin m) (hp : v p ≠ 0)
    (first : ∀ a, a < p → v a = 0) : IsUnit (minor d v p) := by
  classical
  have tri : (minor d v p).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    apply sum_eq_zero
    intro a _
    split
    next h =>
      have e := congrArg Fin.val h
      change i.val+a.val=j.val+p.val at e
      exact first a (by omega)
    next => rfl
  have diag (i : Fin d) : minor d v p i i = v p := by
    unfold minor
    rw [sum_eq_single p]
    · simp
    · intro a _ ne
      exact if_neg (fun h => by
        have e := congrArg Fin.val h
        change i.val+a.val=i.val+p.val at e
        exact ne (by omega))
    · simp
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_upperTriangular tri]
  simp [diag,hp]

theorem onto (v : Fin m → K) (nz : v ≠ 0) :
    Function.Surjective (imageMap d v) := by
  classical
  let support := univ.filter fun i => v i ≠ 0
  have ne : support.Nonempty := by
    by_contra empty
    apply nz
    ext i
    by_contra h
    exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let p := support.min' ne
  have hp : v p ≠ 0 := (mem_filter.mp (min'_mem support ne)).2
  have first (a : Fin m) (h : a < p) : v a = 0 := by
    by_contra bad
    exact (not_le_of_gt h) (min'_le support a (mem_filter.mpr ⟨mem_univ a,bad⟩))
  intro y
  obtain ⟨x,hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (invertibleMinor (d := d) v p hp first)) y
  refine ⟨fun i => ∑ j, if i = addr j p then x j else 0, ?_⟩
  rw [←hx]
  ext i
  change (∑ a, v a * ∑ j, if addr i a = addr j p then x j else 0)
    = ∑ j, (∑ a, if addr i a = addr j p then v a else 0) * x j
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  simp [mul_ite,ite_mul]

theorem restrictOnto (v : Fin m → K) (nz : v ≠ 0) (F : Finset (Fin d)) :
    Function.Surjective (fun z (i : F) => imageMap d v z i) := by
  classical
  intro y
  obtain ⟨z,hz⟩ := onto (d := d) v nz (fun i => if h : i ∈ F then y ⟨i,h⟩ else 0)
  refine ⟨z,?_⟩
  ext i
  simp [hz,i.property]

theorem mass {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq Y] (g : X →+ Y)
    (surj : Function.Surjective g) (y : Y) :
    Fintype.card Y * Fintype.card {x : X // g x = y} = Fintype.card X := by
  have eq (z : Y) : Fintype.card {x : X // g x = z} =
      Fintype.card {x : X // g x = y} := by
    obtain ⟨a,ha⟩ := surj (y-z)
    apply Fintype.card_congr
    refine ⟨fun x => ⟨x.val+a,?_⟩,fun x => ⟨x.val-a,?_⟩,?_,?_⟩
    · rw [map_add,x.property,ha]; abel
    · rw [map_sub,x.property,ha]; abel
    · intro x; apply Subtype.ext; change x.val+a-a=x.val; abel
    · intro x; apply Subtype.ext; exact sub_add_cancel x.val a
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x => g x))
  rw [Fintype.card_sigma] at total
  simp_rw [eq] at total
  simpa using total

theorem balanced [Fintype K] [DecidableEq K] (v : Fin m → K) (nz : v ≠ 0)
    (F : Finset (Fin d)) (y : F → K) :
    Fintype.card K ^ F.card *
      Fintype.card {z : Fin (d+m-1) → K // (fun i : F => imageMap d v z i) = y} =
      Fintype.card K ^ (d+m-1) := by
  let g : (Fin (d+m-1) → K) →+ (F → K) :=
    { toFun := fun z i => imageMap d v z i
      map_zero' := by ext i; simp
      map_add' := by intro a b; ext i; simp }
  have h := mass g (restrictOnto v nz F) y
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, g,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk] using h

/- If a projection into m rows restricted to F has a nonzero left-kernel
   vector, then one of these seed events occurs. Count the union first. -/
variable [Fintype K] [DecidableEq K]

def zeroOn (v : Fin m → K) (F : Finset (Fin d)) :
    Finset (Fin (d+m-1) → K) :=
  univ.filter fun z => (fun i : F => imageMap d v z i) = 0

def badSeeds (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (m : ℕ) (F : Finset (Fin d)) : Finset (Fin (d+m-1) → K) :=
  (univ.erase (0 : Fin m → K)).biUnion (fun v => zeroOn v F)

theorem countBad (m : ℕ) (F : Finset (Fin d)) :
    Fintype.card K ^ F.card * (badSeeds K m F).card ≤
    (Fintype.card K ^ m - 1) * Fintype.card K ^ (d+m-1) := by
  let nz := univ.erase (0 : Fin m → K)
  calc
    _ ≤ Fintype.card K ^ F.card * ∑ v ∈ nz, (zeroOn v F).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ _v ∈ nz, Fintype.card K ^ (d+m-1) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro v hv
      have h := balanced v (ne_of_mem_erase hv) F 0
      rw [Fintype.card_subtype] at h
      exact h
    _ = _ := by simp [nz,card_erase_of_mem,Fintype.card_fun]

/-- Count weighted by choices *before* conditioning. d=m+s, while r=d-|F|
    is the number of forced choices. Supports every F, even the empty one. -/
theorem weightedBad (m s : ℕ) (F : Finset (Fin d)) (hd : d = m+s) :
    Fintype.card K ^ s * (badSeeds K m F).card ≤
    Fintype.card K ^ (d-F.card) * Fintype.card K ^ (d+m-1) := by
  have h := countBad (K := K) m F
  have h' := h.trans (Nat.mul_le_mul_right _ (Nat.sub_le (Fintype.card K ^ m) 1))
  have hf : F.card ≤ d := by simpa using card_le_univ F
  have eq : F.card+(d-F.card)=m+s := by omega
  have hp : 0 < Fintype.card K := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card K ^ F.card by positivity)
  rw [←mul_assoc,←mul_assoc,←pow_add (Fintype.card K) F.card (d-F.card),eq,pow_add]
  calc
    _ = Fintype.card K ^ s * (Fintype.card K ^ F.card * (badSeeds K m F).card) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (Fintype.card K ^ s) h').trans (le_of_eq (by ring))

end Toe37
#print axioms Toe37.weightedBad
#print axioms Toe37.balanced
#print axioms Toe37.invertibleMinor
#print axioms Toe37.onto
#print axioms Toe37.restrictOnto
