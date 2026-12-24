import Switch41
import Oracle
noncomputable section
namespace PSI.Reg43
open Finset Collide37 Issue41 Issue41.AuditRows
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
variable {m : ℕ}
abbrev Z (m : ℕ) := Seed m 80
abbrev Bits := Pos → Bool
abbrev Body (m : ℕ) := Fin 128 → Fin m → Bit
def fee : ℝ := 4/(2:ℝ)^80

/-- Both sides draw the original choice vector once. A refusal never exposes d.
The resumed process receives exactly key and compressed material, not x. -/
def step (b : Bool) (a : AuditRows m) (stop : Z m → ℝ) (s : Score m) :=
  avg fun z => avg fun d => avg fun x : Bits =>
    if x ∈ a.choicesOn z then
      if b then avg fun k => s z d k (a.material z d k)
      else s z d (Issue41.compress d x) (a.actual d x)
    else stop z

theorem expand (b : Bool) (a : AuditRows m) (stop : Z m → ℝ) (s : Score m) :
    step b a stop s =
      (avg fun z => avg fun x : Bits => if x ∈ a.choicesOn z then 0 else stop z) +
      (∑ z, ∑ d, if b then a.reference s z d else a.forward s z d) /
        (2^208 * (Fintype.card (Z m) : ℝ) * 2^335) := by
  let live (z : Z m) (d : DSeed) (x : Bits) :=
    if b then avg fun k => s z d k (a.material z d k)
    else s z d (Issue41.compress d x) (a.actual d x)
  have h (z : Z m) (d : DSeed) :
      avg (fun x : Bits => if x ∈ a.choicesOn z then live z d x else stop z) =
      (avg fun x : Bits => if x ∈ a.choicesOn z then 0 else stop z) +
      (if b then a.reference s z d else a.forward s z d)/(2:ℝ)^208 := by
    have e (x : Bits) : (if x ∈ a.choicesOn z then live z d x else stop z) =
        (if x ∈ a.choicesOn z then 0 else stop z) +
        (if x ∈ a.choicesOn z then live z d x else 0) := by split <;> simp
    have cn : Fintype.card Bits = 2^208 := by
      simp only [Bits,Pos,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    simp_rw [e]
    rw [avg_add]
    congr 1
    simp only [avg,cn,Nat.cast_pow,Nat.cast_ofNat,← sum_filter,filter_mem_eq_inter,univ_inter]
    cases b <;> simp [live,forward,reference]
  change avg (fun z => avg (fun d => avg (fun x : Bits =>
    if x ∈ a.choicesOn z then live z d x else stop z))) = _
  simp_rw [h,avg_add,avg_const]
  rw [add_right_inj]
  have cd : Fintype.card DSeed = 2^335 := by
    simp only [DSeed,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  simp only [avg,cd,← sum_div,div_div, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_right_comm (2^208 : ℝ) (2^335)]

theorem replaceOne (a : AuditRows m) (fail : Z m → ℝ) (s : Score m)
    (safe : ∀ z d k t, s z d k t ∈ Set.Icc (0:ℝ) 1) :
    |step false a fail s - step true a fail s| ≤ fee := by
  rw [expand,expand]
  simp only [Bool.false_eq_true,↓reduceIte]
  exact a.switch s safe _

theorem bounded (b : Bool) (a : AuditRows m) (stop : Z m → ℝ) (s : Score m)
    (f : ∀ z, stop z ∈ Set.Icc (0:ℝ) 1)
    (g : ∀ z d k t, s z d k t ∈ Set.Icc (0:ℝ) 1) : step b a stop s ∈ Set.Icc (0:ℝ) 1 := by
  apply Sim.unit_avg
  intro z
  apply Sim.unit_avg
  intro d
  apply Sim.unit_avg
  intro x
  split
  · split
    · exact Sim.unit_avg _ fun _ => g _ _ _ _
    · exact g _ _ _ _
  · exact f z

theorem contract (a : AuditRows m) (stop : Z m → ℝ) (s t : Score m) {ε : ℝ}
    (he : 0 ≤ ε) (h : ∀ z d k x, |s z d k x - t z d k x| ≤ ε) :
    |step true a stop s - step true a stop t| ≤ ε := by
  apply Sim.avg_gap
  intro z
  apply Sim.avg_gap
  intro d
  apply Sim.avg_gap
  intro x
  split
  · exact Sim.avg_gap _ _ _ fun _ => h _ _ _ _
  · simpa using he
end PSI.Reg43
