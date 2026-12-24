import Register40
import Oracle39

noncomputable section
namespace PSI.Refine40
open Cut39
open scoped Classical

/-- Batch, tree and ROT block names may be disjoint components of Id.
P carries a full page identifier (session, level or row, domain and salt). -/
inductive Addr (Id P : Type) where
  | top (i : Id) (p : P) (branch : Bool) (word : Word)
  | tree (i : Id) (p : P) (word : Word)
  | rot (i : Id) (p : P) (branch : Bool) (word : Word)
  | other (p : P)

structure Reference (Id P : Type) where
  upper : Id → P → Bool × Word
  missing : Id → P → Option Word
  chosen : Id → P → Bool × Word

variable {Id P R : Type}

/-- Return the unique active unselected branch or hole offset, and the
argument actually supplied by the observer. -/
def locate (v : Reference Id P) : Addr Id P → Option (Id × Word × Word)
  | .top i p b z =>
    if b = (v.upper i p).1 then none else some (i,(v.upper i p).2,z)
  | .tree i p z => (v.missing i p).map (fun k => (i,k,z))
  | .rot i p b z =>
    if b = (v.chosen i p).1 then none else some (i,(v.chosen i p).2,z)
  | .other _ => none

def patch (v : Reference Id P) (t : Addr Id P → R)
    (privatePage : (Id → Word) → Addr Id P → R) (x : Id → Word) (q : Addr Id P) : R :=
  match locate v q with
  | none => t q
  | some (i,k,z) => if z = k + x i then privatePage x q else t q

def nominates (v : Reference Id P) (q : Addr Id P) (x : Id → Word) : Prop :=
  match locate v q with
  | none => False
  | some (i,k,z) => z-k = x i

lemma untouched (v : Reference Id P) (t : Addr Id P → R)
    (a : (Id → Word) → Addr Id P → R) (x : Id → Word) (q : Addr Id P)
    (hn : ¬ nominates v q x) : patch v t a x q = t q := by
  unfold patch
  unfold nominates at hn
  cases h : locate v q with
  | none => rfl
  | some r =>
    obtain ⟨i,k,z⟩ := r
    rw [h] at hn
    exact if_neg (fun e => hn (by change z-k = x i; rw [e,add_sub_cancel_left]))

variable [Fintype Id]

lemma oneAddress (v : Reference Id P) (q : Addr Id P) :
    avg (fun x => if nominates v q x then (1:ℝ) else 0) ≤ 1 / (2:ℝ)^128 := by
  cases h : locate v q with
  | none => simp [nominates,h]
  | some r =>
    obtain ⟨i,k,z⟩ := r
    let proj : (Id → Word) →+ Word := ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩
    have hs : Function.Surjective proj := fun y => ⟨fun _ => y,rfl⟩
    have hz := onto_uniform proj hs (fun y => if z-k = y then (1:ℝ) else 0)
    rw [avg_same,wordCard,Nat.cast_pow,Nat.cast_ofNat] at hz
    simpa only [nominates,h,proj,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using hz.le

def hit (v : Reference Id P) (qs : List (Addr Id P)) (x : Id → Word) : Prop :=
  ∃ q ∈ qs, nominates v q x

lemma logMass (v : Reference Id P) (qs : List (Addr Id P)) :
    avg (fun x => if hit v qs x then (1:ℝ) else 0) ≤ qs.length / (2:ℝ)^128 := by
  induction qs with
  | nil => simp [hit]
  | cons a qs ih =>
    have h := add_le_add (oneAddress v a) ih
    rw [← avg_add,← add_div,add_comm (1:ℝ)] at h
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    refine le_trans (avg_mono ?_) h
    intro x
    have hc : hit v (a::qs) x ↔ nominates v a x ∨ hit v qs x := by simp [hit]
    by_cases u : nominates v a x <;> by_cases w : hit v qs x <;> simp [hc,u,w]

/-- One adaptive log, including any queries following rejection. The
weight need not be independent of x. No division by acceptance probability. -/
theorem pageGap (p : Sim.Query (Addr Id P) R ℝ) (t : Addr Id P → R)
    (v : Reference Id P) (a : (Id → Word) → Addr Id P → R)
    (safe : ∀ h, UnitScore (Sim.evaluate h p)) (wt : (Id → Word) → ℝ) (hw : Safe wt)
    (n : ℕ) (bound : (Sim.logOf t p).length ≤ n) :
    |avg (fun x => wt x * (Sim.evaluate (patch v t a x) p - Sim.evaluate t p))| ≤
      n / (2:ℝ)^128 := by
  refine (avg_abs_le _).trans (le_trans ?_ ((logMass v (Sim.logOf t p)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity))))
  apply avg_mono
  intro x
  split
  · rw [abs_mul,abs_of_nonneg (hw x).1]
    refine mul_le_one₀ (hw x).2 (abs_nonneg _) ?_
    have u := safe (patch v t a x)
    have w := safe t
    rw [abs_le]
    constructor <;> linarith only [u.1,u.2,w.1,w.2]
  · next h =>
    have ht : ∀ q ∈ Sim.logOf t p, patch v t a x q = t q :=
      fun q hq => untouched v t a x q (fun e => h ⟨q,hq,e⟩)
    simp [(Sim.replay t (patch v t a x) p ht).1]

end PSI.Refine40
