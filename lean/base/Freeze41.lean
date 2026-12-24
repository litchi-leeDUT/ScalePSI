import Close41
import Algebra40

noncomputable section
namespace PSI.Reduction41
open Cut39 Refine40 Polynomial
open scoped Classical
variable {K B N D A : Type} [Field K] [Fintype K]

/-- A list of all digest inputs before the corrupt commitment was sent.
Messages are whole vectors. Filtering by digest is optional. -/
structure Lock (K B : Type) [Field K] (n : ℕ) where
  log : List (B × (Fin n → K))
  bound : log.length ≤ 2^40
  declared : Fin n → K
  actual : Fin n → K
  tag : Fin n → K
  own : K
  wrong : ∃ i, actual i + declared i ≠ 0

namespace Lock
variable {n : ℕ}

def errors (l : Lock K B n) :=
  Finset.univ.filter (fun i => l.actual i + l.declared i ≠ 0)

omit [Fintype K] in
lemma has (l : Lock K B n) : l.errors.Nonempty := by
  obtain ⟨i,h⟩ := l.wrong
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

def first (l : Lock K B n) := l.errors.min' l.has

omit [Fintype K] in
theorem earliest (l : Lock K B n) :
    l.actual l.first + l.declared l.first ≠ 0 ∧
    ∀ i < l.first, l.actual i + l.declared i = 0 := by
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ l.has)).2,?_⟩
  intro i hi
  by_contra h
  exact (not_le_of_gt hi) (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

/-- l.tag is the corruption-side constant after the public correction. -/
def vector (l : Lock K B n) (k : K) (i : Fin n) :=
  l.tag i + (l.own+k)*(l.actual i+l.declared i)

def bad (l : Lock K B n) : BadOpen K where
  refTag := l.tag l.first
  own := l.own
  actual := l.actual l.first
  sent := l.declared l.first
  wrong := l.earliest.1
  candidates := l.log.map (fun r => r.2 l.first)
  bounded := by rw [List.length_map]; exact l.bound.trans (by decide)

omit [Fintype K] in
theorem accepted (l : Lock K B n) (k : K) (salt : B)
    (frozen : (salt,l.vector k) ∈ l.log) :
    (l.bad.hits l.bad.candidates).eval k = 0 := by
  rw [BadOpen.exactHit]
  exact List.mem_map.mpr ⟨(salt,l.vector k),frozen,rfl⟩

omit [Fintype K] in
theorem split (l : Lock K B n) (k : K) (salt : B) (table : B × (Fin n → K) → N) (digest : N)
    (ok : table (salt,l.vector k) = digest) :
    (l.bad.hits l.bad.candidates).eval k = 0 ∨
      (salt,l.vector k) ∉ l.log ∧ table (salt,l.vector k) = digest := by
  by_cases h : (salt,l.vector k) ∈ l.log
  · exact Or.inl (l.accepted k salt h)
  · exact Or.inr ⟨h,ok⟩

/-- The exception is an actual match to a previously queried vector.
Late openings must first be treated by the separate oracle switch. -/
def matched (out : Bool) (l : D → Lock K B n) (d : D) (w k : K) :=
  ∃ salt, (salt,(l d).vector (if out then w else k)) ∈ (l d).log

theorem frozenCost (out : Bool) (l : D → Lock K B n) (d : D) :
    avg (fun w => avg (fun k => if matched out l d w k then (1:ℝ) else 0)) ≤
      ((2^40:ℕ):ℝ) / Fintype.card K := by
  let m := (l d).bad
  let t := m.hits m.candidates
  have size : t.natDegree ≤ 2^40 := (m.cost _).trans (by
    change ((l d).log.map _).length ≤ _
    rw [List.length_map]
    exact (l d).bound)
  have hz : avg (fun x => one (t.eval x) 0) ≤ ((2^40:ℕ):ℝ) / Fintype.card K :=
    (roots_test id Function.injective_id t (m.nonzero _)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by positivity))
  have hit (w k : K) :
      (if matched out l d w k then (1:ℝ) else 0) ≤ one (t.eval (if out then w else k)) 0 := by
    split
    · next h =>
      obtain ⟨s,hs⟩ := h
      exact le_of_eq (if_pos ((l d).accepted _ s hs) : one (t.eval _) 0 = 1).symm
    · exact ite_nonneg zero_le_one le_rfl
  refine le_trans (avg_mono (fun w => avg_mono (hit w))) ?_
  cases out <;> simp only [Bool.false_eq_true,↓reduceIte,avg_const] <;> exact hz

theorem guard {ε : ℝ} (out : Bool) (l : D → Lock K B n)
    (escape stop : Family D K A) (sound : Sound ε stop) :
    Sound (((2^40:ℕ):ℝ)/Fintype.card K + ε)
      (fun k => exceptional (matched out l) (escape k) (stop k)) :=
  firstSound _ (frozenCost out l) _ _ sound

end Lock
end PSI.Reduction41
