import Uniform
/- One simultaneous transport for the two orientations of registered COT.
The first coordinate of Visible is discarded only after reconstruction. -/
noncomputable section
namespace PSI.Refine40
open scoped Classical
variable {H A M : Type} [AddCommGroup H] [AddCommGroup A] [AddCommGroup M]

abbrev Visible (H A M : Type) := H × A × M

def project (p : A) (m : M) (cross : H → A → M) :
    Equiv.Perm (Visible H A M) where
  toFun r := (r.1, p + r.2.1, m + r.2.2 + cross r.1 (p + r.2.1))
  invFun z := (z.1, z.2.1 - p, z.2.2 - cross z.1 z.2.1 - m)
  left_inv := by rintro ⟨h,a,b⟩; simp
  right_inv := by rintro ⟨h,a,b⟩; simp

variable [Fintype H] [Fintype A] [Fintype M]

/-- Keep every public mask. The inverse never uses the new private coordinate. -/
theorem postLaw (p : A) (m : M) (cross : H → A → M)
    (score : Visible H A M → Visible H A M → H → ℝ) :
    let e := project p m cross
    avg (fun r => avg (fun x => score r (e r) (x+r.1))) =
      avg (fun z => avg (fun y => score (e.symm z) z y)) := by
  intro e
  rw [← avg_equiv e (fun z => avg (fun y => score (e.symm z) z y))]
  apply avg_ext
  intro r
  rw [e.symm_apply_apply]
  exact avg_equiv (Equiv.addRight r.1) (score r (e r))

theorem weightedPost (p : A) (m : M) (cross : H → A → M)
    (weight : Visible H A M → Visible H A M → ℝ) (test : H → ℝ) :
    let e := project p m cross
    avg (fun r => avg (fun x => weight r (e r) * test (x+r.1))) =
      avg (fun r => weight r (e r)) * avg test := by
  intro e
  rw [← avg_mul]
  apply avg_ext
  intro r
  rw [mul_avg]
  exact congrArg (weight r (e r) * ·) (avg_equiv (Equiv.addRight r.1) test)

abbrev Bit := ZMod 2
abbrev Word := Fin 128 → Bit
abbrev Row {N : Type} (J : N → Type) := (i : N) → J i → Bit
abbrev Matrix {N : Type} (J : N → Type) := (i : N) → J i → Word
variable {S R : Type} {I : S → Type} {J : R → Type}

def outer (d : S → Word) (u : Row I) : Matrix I :=
  fun i j k => d i k * u i j

/-- The same d applies to every column of an identity, including different
windows. I i may itself be the disjoint union of all its slices. -/
theorem relation (d f : S → Word) (u a : Row I) (v w b : Matrix I)
    (h : v = w + outer d u) :
    v + b + outer d a = (w + b + outer f (u+a)) + outer (d+f) (u+a) := by
  rw [h]
  funext i j k
  simp only [Pi.add_apply,outer,add_mul,mul_add]
  linear_combination -(u i j + a i j) * CharTwo.add_self_eq_zero (f i k)

abbrev Hidden (I : S → Type) (_J : R → Type) := Row I × (R → Word)
abbrev Given (_I : S → Type) (J : R → Type) := (S → Word) × Row J
abbrev Labels (I : S → Type) (J : R → Type) := Matrix I × Matrix J
abbrev Tape (I : S → Type) (J : R → Type) :=
  Visible (Hidden I J) (Given I J) (Labels I J)

def both (d : S → Word) (u : Row J) (v : Matrix I) (w : Matrix J) :
    Equiv.Perm (Tape I J) :=
  project (d,u) (v,w) (fun h z => (outer d h.1, outer h.2 z.2))

set_option maxHeartbeats 1200000 in
/-- Actual tape order: ((aS,fR),(fS,aR),(bS,bR)). -/
theorem actualRegistration [Fintype S] [Fintype R] [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
    (d : S → Word) (u : Row J) (v : Matrix I) (w : Matrix J)
    (score : Tape I J → Tape I J → Hidden I J → ℝ) :
    avg (fun r : Tape I J => avg (fun x : Hidden I J =>
      score r (r.1, (d+r.2.1.1,u+r.2.1.2),
        (v+r.2.2.1+outer d r.1.1, w+r.2.2.2+outer r.1.2 (u+r.2.1.2)))
        (x.1+r.1.1,x.2+r.1.2))) =
    avg (fun z => avg (fun y => score ((both d u v w).symm z) z y)) :=
  postLaw (H := Hidden I J) (A := Given I J) (M := Labels I J) (d,u) (v,w) (fun h z => (outer d h.1, outer h.2 z.2)) score

theorem wordCard : Fintype.card Word = 2^128 := by
  simp [Word,Bit,Fintype.card_fun,ZMod.card]

end PSI.Refine40
