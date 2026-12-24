import Algebra40
import Register40

noncomputable section
namespace PSI.Refine40
open Cut39 Polynomial
open scoped Classical
variable {D K A : Type} [Field K]

inductive Kind where
  | incoming | reference | offset | additive | route | ratio | response
  deriving DecidableEq, Repr

def kind (corruptA : Bool) (t : Slot) : Kind :=
  if t.fromA == corruptA then .incoming else
  match t.codec with
  | "offset" => .offset
  | "tau" => .route
  | "ratio" => .ratio
  | "response" => .response
  | "bits" | "field" => .additive
  | _ => .reference

def whereKind (c : Bool) (k : Kind) := (online.filter (fun t => kind c t == k)).map Slot.number

theorem schedule :
    whereKind true .offset = [83825] ∧ whereKind false .offset = [83824] ∧
    whereKind true .route = [] ∧ whereKind false .route = [83830] ∧
    whereKind true .ratio = [] ∧ whereKind false .ratio = [83831] ∧
    whereKind true .response = [83854] ∧ whereKind false .response = [83852,83896] ∧
    (whereKind true .incoming).length + (whereKind false .incoming).length = 79 := by decide

abbrev RouteIndex := Fin 66048
abbrev Offset := Fin 65536 → Fin 127 → Bit

/-- raw is evaluated before the v39 change of coordinates. -/
structure Sampler (D K A : Type) where
  C : Type
  [finite : Fintype C]
  [inhabited : Nonempty C]
  raw : D → K → K → C → A
  encode : D → K → K → Equiv.Perm C
  read : C → A
  same : ∀ d w k r, raw d w k r = read (encode d w k r)
attribute [instance] Sampler.finite Sampler.inhabited

/-- No caller-supplied reindexing or polynomial roots. One invocation
draws fresh coins. Any previous public answer is in the record. -/
inductive Packet (D K A : Type) [Field K] : Kind → Type 1 where
  | incoming (out : A) : Packet D K A .incoming
  | reference {X : Type} [Fintype X] [Nonempty X] (send : X → A) : Packet D K A .reference
  | offset (v : D → K → K → Offset) (send : Offset → A) : Packet D K A .offset
  | additive {X : Type} [AddCommGroup X] [Fintype X]
      (v : D → K → K → X) (send : X → A) : Packet D K A .additive
  | route (place : D → K → K → Equiv.Perm RouteIndex)
      (send : Equiv.Perm RouteIndex → A) : Packet D K A .route
  | ratio (slots : D → K → K → RouteIndex → Kˣ)
      (send : (RouteIndex → Kˣ) → A) : Packet D K A .ratio
  | response {J : Type} (c : K) (keys : J → K) (e : Form K J) (h : e.height ≤ 33)
      (value : D → K → K → J → K) (send : K[X] → A) : Packet D K A .response

def translate {T : Type} [AddCommGroup T] [Fintype T]
    (v : D → K → K → T) (send : T → A) : Sampler D K A where
  C := T
  raw d w k r := send (v d w k + r)
  encode d w k := Equiv.addLeft (v d w k)
  read := send
  same _ _ _ _ := rfl

variable [Fintype K]

def compile {t : Kind} : Packet D K A t → Sampler D K A
  | .incoming out =>
    { C := Unit
      raw := fun _ _ _ _ => out
      encode := fun _ _ _ => Equiv.refl _
      read := fun _ => out
      same := fun _ _ _ _ => rfl }
  | @Packet.reference _ _ _ _ T _ _ send =>
    { C := T
      raw := fun _ _ _ => send
      encode := fun _ _ _ => Equiv.refl _
      read := send
      same := fun _ _ _ _ => rfl }
  | .offset v send => translate v send
  | @Packet.additive _ _ _ _ T group fin v send => @translate D K A T group fin v send
  | .route place send =>
    { C := Equiv.Perm RouteIndex
      raw := fun d w k σ => send (σ.symm.trans (place d w k))
      encode := fun d w k => Sim.routeMask (place d w k)
      read := send
      same := fun _ _ _ _ => rfl }
  | .ratio slots send =>
    { C := RouteIndex → Kˣ
      raw := fun d w k r => send (fun i => slots d w k i / r i)
      encode := fun d w k => Equiv.piCongrRight fun i => Sim.scaleMask (slots d w k i)
      read := send
      same := fun _ _ _ _ => rfl }
  | .response c keys e h value send =>
    { C := Pad K 32
      inhabited := ⟨⟨0,by simp⟩⟩
      raw := fun d w k r => send (e.poly c keys (value d w k) + (X-C c)*r.val)
      encode := fun d w k => Sim.witnessMask c (e.poly c keys (value d w k))
        ((e.degreeBound c keys (value d w k)).trans h)
      read := fun r => send (Sim.simulateProof c (e.checkAt keys) r)
      same := fun d w k r => congrArg send (e.response c keys (value d w k) h r).symm }

end PSI.Refine40
