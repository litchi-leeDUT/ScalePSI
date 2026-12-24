import Program39

noncomputable section
namespace PSI.Cut39
open scoped Classical
open Polynomial
variable {D K I J L H S Q R : Type} [Field K]

/- S retains the adversary's state, observations, public openings and
   queried values. Only a live comparison is augmented with x and C0. -/
structure Snap (S I L K : Type) where
  trace : S
  extracted : I → L
  raw : I → K × K

structure Ports (I K L : Type) where
  own : K
  ownsConstant : Bool
  inputPad : I → L
  offset : I → L
  q : I → K × K
  b : I → K × K
  qb : I → K × K
  diff : I → K
  finalOpen : I → K

def reference (v : Ports I K L) (i : I) : K × K :=
  let d := v.diff i
  let c := v.finalOpen i
  let z := if v.ownsConstant then d else 0
  ((v.qb i).1 + d*(v.b i).1 + c*((v.q i).1 + z),
   (v.qb i).2 + d*(v.b i).2 + c*((v.q i).2 + v.own*d))

def snap [AddCommGroup L] (v : Ports I K L) (s : S) : Snap S I L K :=
  ⟨s,fun i => v.offset i - v.inputPad i,reference v⟩

lemma fixedInput [AddCommGroup L] (v : Ports I K L) (s : S) (x : I → L)
    (h : ∀ i, x i + v.inputPad i = v.offset i) : (snap v s).extracted = x := by
  ext i
  exact (eq_sub_iff_add_eq.mpr (h i)).symm

lemma publicPrivate [CharP K 2] (p r : Ports I K L) (i : I) (x q b f : K)
    (same : r.diff i = p.diff i) (same' : r.finalOpen i = p.finalOpen i)
    (owners : r.ownsConstant = !p.ownsConstant)
    (d : p.diff i = x+q) (c : p.finalOpen i = f+b)
    (qq : (p.q i).1 + (r.q i).1 = q) (bb : (p.b i).1 + (r.b i).1 = b)
    (qb : (p.qb i).1 + (r.qb i).1 = q*b)
    (tq : (p.q i).2 + (r.q i).2 = (p.own+r.own)*q)
    (tb : (p.b i).2 + (r.b i).2 = (p.own+r.own)*b)
    (tqb : (p.qb i).2 + (r.qb i).2 = (p.own+r.own)*(q*b)) :
    reference p i + reference r i = (x*f,(p.own+r.own)*(x*f)) := by
  apply Prod.ext
  · change (reference p i).1 + (reference r i).1 = x*f
    simp only [reference,same,same',owners,d,c]
    rw [← final_product x q b f,← qb,← bb,← qq]
    cases p.ownsConstant <;> simp <;> ring
  · change (reference p i).2 + (reference r i).2 = (p.own+r.own)*(x*f)
    simp only [reference,same,same',d,c]
    rw [← final_product x q b f]
    linear_combination tqb + (x+q)*tb + (f+b)*tq

/- A product of correlated, adaptive mask changes, not a claim of
   independent disclosure of two coordinates made from the same pad. -/
def coupled {X Y : Type} (e : Equiv.Perm X) (later : X → Equiv.Perm Y) :
    Equiv.Perm (X × Y) where
  toFun p := (e p.1,later (e p.1) p.2)
  invFun p := (e.symm p.1,(later p.1).symm p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def bobTape (π : Equiv.Perm J) (z : Equiv.Perm J → J → Kˣ) :
    Equiv.Perm (Equiv.Perm J × (J → Kˣ)) :=
  coupled (Sim.routeMask π) (fun τ => Equiv.piCongrRight fun j => Sim.scaleMask (z τ j))

lemma bobTapeSpec (π σ : Equiv.Perm J) (z : Equiv.Perm J → J → Kˣ) (r : J → Kˣ) (j : J) :
    let o := bobTape π z (σ,r)
    o.1 (σ j) = π j ∧ o.2 j * r j = z o.1 j := by
  exact ⟨Sim.route_law π σ j, div_mul_cancel (z _ j) (r j)⟩

def aliceTape (coeff : J → K) : Equiv.Perm (J → K) := Equiv.addLeft coeff

lemma aliceTapeSpec [CharP K 2] (coeff b : J → K) :
    aliceTape coeff b + b = coeff := by
  ext j
  change coeff j + b j + b j = coeff j
  rw [add_assoc, cancelPair,add_zero]

lemma maskedOpening [CharP K 2] (value corruptRef sent : K) :
    value + ((value+corruptRef)+sent) = corruptRef + sent := Sim.open_layer _ _ _

def oldInput [CharP K 2] (a shift image offset : K) := a+shift+image+offset

lemma bindOnce [CharP K 2] (a shift image offset x : K)
    (wire : offset = a+shift+image+x) : oldInput a shift image offset = x := by
  unfold oldInput
  rw [wire,←add_assoc,cancelPair,zero_add]

lemma compressedCoordinate [CharP K 2] (t u w b : K) :
    (b+t*u+w)+w+t • u = b := by
  rw [add_assoc (b+t*u), cancelPair,add_zero,smul_eq_mul,add_assoc,cancelPair,add_zero]

lemma shiftedCoordinate [CharP K 2] [AddCommGroup H] [Module K H] (k : K) (u b : H) :
    (b+k • u)+k • u = b := by
  rw [add_assoc,← add_smul,cancelPair,zero_smul,add_zero]

lemma proofCoordinate {m : ℕ} (c y : K) (p : K[X]) (hp : p.natDegree ≤ m+1)
    (hy : p.eval c = y) (r : Pad K m) :
    Sim.simulateProof c y (Sim.witnessMask c p hp r) = (respond c p hp r).val := by
  subst y
  exact Sim.proof_message c p hp r
end PSI.Cut39
