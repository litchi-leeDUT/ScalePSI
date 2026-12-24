import Sampling
import Oracle
/-! Distributional adapters for the raw correlated ports. A shared key
or OT difference is a parameter, fixed across all addressed coordinates. -/
noncomputable section
namespace PSI.Sim
open Polynomial
open scoped Classical
variable {J B K I : Type} [AddCommGroup J] [AddCommGroup B] [Field K]

def subspaceBind (ι : J → K) (x : J) (c : K) : Equiv.Perm (J × K) where
  toFun p := (x + p.1,p.2+c*ι p.1)
  invFun p := (p.1-x,p.2-c*ι (p.1-x))
  left_inv := by rintro ⟨r,m⟩; simp
  right_inv := by rintro ⟨d,v⟩; simp

def otSplit (choice : Bool) : Equiv.Perm (B × B) where
  toFun p := (if choice then p.2 else p.1,p.2-p.1)
  invFun p := if choice then (p.1-p.2,p.1) else (p.1,p.1+p.2)
  left_inv := by rintro ⟨a,b⟩; cases choice <;> simp
  right_inv := by rintro ⟨v,d⟩; cases choice <;> simp

def cotSelected (choice : Bool) (delta : B) : Equiv.Perm B :=
  Equiv.addRight (if choice then delta else 0)

def volePort (c v : K) : Equiv.Perm K := Equiv.addRight (c*v)

def mixPorts (ι : J → K) (x : I → J) (c : K) (choice : I → Bool)
    (delta : B) (v : I → K) :
    Equiv.Perm (I → (J × K) × (B × B) × B × K) :=
  Equiv.piCongrRight fun i =>
    Equiv.prodCongr (subspaceBind ι (x i) c)
      (Equiv.prodCongr (otSplit (choice i))
        (Equiv.prodCongr (cotSelected (choice i) delta) (volePort c (v i))))

theorem joint_ports [Fintype J] [Fintype B] [Fintype I] [Fintype K]
    (ι : J → K) (x : I → J) (c : K) (choice : I → Bool) (delta : B) (v : I → K)
    (obs : (I → (J × K) × (B × B) × B × K) → ℝ) :
    avg (fun tape => obs (mixPorts ι x c choice delta v tape)) = avg obs :=
  avg_equiv (mixPorts ι x c choice delta v) obs

def routeMask (π : Equiv.Perm I) : Equiv.Perm (Equiv.Perm I) where
  toFun σ := σ.symm.trans π
  invFun τ := π.trans τ.symm
  left_inv := by intro σ; ext x; simp
  right_inv := by intro τ; ext x; simp

lemma route_law (π σ : Equiv.Perm I) (i : I) :
    routeMask π σ (σ i) = π i := by simp [routeMask]

def scaleMask (z : Kˣ) : Equiv.Perm Kˣ where
  toFun r := z / r
  invFun u := z / u
  left_inv := by intro r; change z / (z / r) = r; rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right]
  right_inv := by intro r; change z / (z / r) = r; rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right]

lemma open_layer [CharP K 2] (v ref sent : K) :
    v + ((v+ref)+sent) = ref + sent := by
  rw [← add_assoc,← add_assoc,cancelPair,zero_add]

/-- The honest witness polynomial and the verifier-only constant polynomial
use exactly the same response fiber, via an explicit permutation of the pad. -/
def witnessMask {d : ℕ} (c : K) (p : K[X]) (hp : p.natDegree ≤ d+1) :
    Equiv.Perm (Pad K d) :=
  let e := Equiv.ofBijective _ (response_bijection c p hp)
  let e' := Equiv.ofBijective _ (response_bijection c (C (p.eval c))
    (show (C (p.eval c)).natDegree ≤ d+1 by simp))
  let transport : Fiber d c (p.eval c) ≃ Fiber d c (eval c (C (p.eval c))) :=
    ⟨fun r => ⟨r.val,r.property.1,by simpa using r.property.2⟩,
     fun r => ⟨r.val,r.property.1,by simpa using r.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  (e.trans transport).trans e'.symm

def simulateProof {d : ℕ} (c y : K) (r : Pad K d) : K[X] :=
  (respond c (C y) (show (C y).natDegree ≤ d+1 by simp) r).val

theorem proof_message {d : ℕ} (c : K) (p : K[X]) (hp : p.natDegree ≤ d+1) (r : Pad K d) :
    simulateProof c (p.eval c) (witnessMask c p hp r) = (respond c p hp r).val := by
  unfold simulateProof witnessMask
  dsimp only [Equiv.trans_apply]
  let e' := Equiv.ofBijective _ (response_bijection c (C (p.eval c))
    (show (C (p.eval c)).natDegree ≤ d+1 by simp))
  let w := respond c p hp r
  let y : Fiber d c (eval c (C (p.eval c))) := ⟨w.val,w.property.1,by simpa using w.property.2⟩
  exact congrArg (fun a => a.val) (e'.apply_symm_apply y)

theorem proof_view [Fintype K] {d : ℕ} (c : K) (p : K[X])
    (hp : p.natDegree ≤ d+1) (obs : K[X] → ℝ) :
    avg (fun r : Pad K d => obs (respond c p hp r).val) =
    avg (fun r : Pad K d => obs (simulateProof c (p.eval c) r)) := by
  rw [← avg_equiv (witnessMask c p hp) (fun r => obs (simulateProof c (p.eval c) r))]
  simp_rw [proof_message]

theorem hidden_tree_node {A S W : Type} [Fintype A] [Fintype W] [Nonempty W] [Fintype K]
    (p : Query A W S) (addr : K → A) (ha : Function.Injective addr)
    (known : S → K) (q : ℕ) (limit : ∀ h, (logOf h p).length ≤ q) :
    avg (fun delta => avg (prior p (fun s => addr (delta + known s)))) ≤
    q / (Fintype.card K : ℝ) :=
  hidden_address p (fun s delta => addr (delta + known s))
    (fun _ _ _ h => add_right_cancel (ha h)) q limit
end PSI.Sim
