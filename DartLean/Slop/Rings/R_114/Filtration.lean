module

public import DartLean.Slop.Rings.R_114.Truncation
public import DartLean.Slop.Rings.R_114.WordRep

@[expose] public section

namespace DartLean

namespace R_114T

/-! # The `A/A²` decomposition of `RING_000114`

Every element of `R_114` is `λ·1 + (linear combination of the seven generators) + d` with `d`
"deep", meaning `d ∈ A²`: concretely, `d` has zero image in the degree-`≤1` part of the
truncation `BB` and `d·A·A = A·d·A = A·A·d = 0` (all of which hold for `A²` because `A⁴ = 0`).

Being deep is preserved by the operations used in an induction over the free algebra, so the
decomposition follows from `FreeAlgebra.induction` with no submodule bookkeeping. -/

@[simp] theorem theta_gen (i : Fin 7) : theta (DartLean.R_114.W.gen i) = genB i := by
  simp [DartLean.R_114.W.gen]

/-- The linear combination `∑ xᵢ gᵢ`. -/
noncomputable def Lc (x : Fin 7 → ZMod 2) : R_114 := ∑ i, x i • DartLean.R_114.W.gen i

@[simp] theorem Lc_zero : Lc 0 = 0 := by simp [Lc]

theorem Lc_add (x y : Fin 7 → ZMod 2) : Lc (x + y) = Lc x + Lc y := by
  simp [Lc, add_smul, Finset.sum_add_distrib]

theorem Lc_single (i : Fin 7) : Lc (fun k => if k = i then 1 else 0) = DartLean.R_114.W.gen i := by
  simp [Lc, Finset.sum_ite_eq']

@[simp] theorem eps_Lc (x : Fin 7 → ZMod 2) : R_114.eps (Lc x) = 0 := by
  simp [Lc, map_sum, map_smul]

@[simp] theorem theta_Lc_lam (x : Fin 7 → ZMod 2) : (theta (Lc x)).lam = 0 := by
  rw [lam_theta, eps_Lc]

theorem theta_Lc_lin (x : Fin 7 → ZMod 2) (k : Fin 7) : (theta (Lc x)).lin k = x k := by
  rw [Lc, map_sum]
  have : ∀ i : Fin 7, (theta (x i • DartLean.R_114.W.gen i)).lin k = if i = k then x k else 0 := by
    intro i
    rw [map_smul, theta_gen]
    by_cases h : i = k
    · subst h; simp [genB]
    · simp [genB, BB.smul_lin, Ne.symm h, ite_eq_right h]
  calc (∑ i, theta (x i • DartLean.R_114.W.gen i)).lin k = ∑ i, (theta (x i • DartLean.R_114.W.gen i)).lin k := by
        induction (Finset.univ : Finset (Fin 7)) using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp
    _ = x k := by rw [Finset.sum_congr rfl (fun i _ => this i)]; simp

/-- `d` is *deep*: it lies in `A²`. -/
def Deep (u : R_114) : Prop :=
  (theta u).lam = 0 ∧ (∀ k, (theta u).lin k = 0) ∧
    ∀ p q : R_114, R_114.eps p = 0 → R_114.eps q = 0 →
      u * p * q = 0 ∧ p * u * q = 0 ∧ p * q * u = 0

theorem Deep.zero : Deep 0 := by
  refine ⟨by simp, by simp, fun p q _ _ => ⟨by simp, by simp, by simp⟩⟩

theorem Deep.add {u v : R_114} (hu : Deep u) (hv : Deep v) : Deep (u + v) := by
  refine ⟨by simp [hu.1, hv.1], fun k => by simp [hu.2.1 k, hv.2.1 k], fun p q hp hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hu.2.2 p q hp hq
  obtain ⟨g1, g2, g3⟩ := hv.2.2 p q hp hq
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul, add_mul, h1, g1, add_zero]
  · rw [mul_add, add_mul, h2, g2, add_zero]
  · rw [mul_add, h3, g3, add_zero]

theorem Deep.mul_left (r : R_114) {d : R_114} (hd : Deep d) : Deep (r * d) := by
  refine ⟨by simp [hd.1], fun k => by simp [hd.1, hd.2.1 k], fun p q hp hq => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, ← mul_assoc d, (hd.2.2 p q hp hq).1, mul_zero]
  · have h : p * (r * d) * q = (p * r) * d * q := by rw [mul_assoc p r d]
    rw [h, (hd.2.2 (p * r) q (by rw [map_mul, hp, zero_mul]) hq).2.1]
  · have h : p * q * (r * d) = p * (q * r) * d := by
      rw [mul_assoc p q (r * d), ← mul_assoc q r d, ← mul_assoc p (q * r) d]
    rw [h, (hd.2.2 p (q * r) hp (by rw [map_mul, hq, zero_mul])).2.2]

theorem Deep.mul_right {d : R_114} (hd : Deep d) (r : R_114) : Deep (d * r) := by
  refine ⟨by simp [hd.1], fun k => by simp [hd.1, hd.2.1 k], fun p q hp hq => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have h : d * r * p * q = d * (r * p) * q := by rw [mul_assoc d r p]
    rw [h, (hd.2.2 (r * p) q (by rw [map_mul, hp, mul_zero]) hq).1]
  · have h : p * (d * r) * q = p * d * (r * q) := by
      rw [← mul_assoc p d r, mul_assoc (p * d) r q]
    rw [h, (hd.2.2 p (r * q) hp (by rw [map_mul, hq, mul_zero])).2.1]
  · have h : p * q * (d * r) = (p * q * d) * r := by rw [mul_assoc (p * q) d r]
    rw [h, (hd.2.2 p q hp hq).2.2, zero_mul]

theorem Deep.of_mul {p q : R_114} (hp : R_114.eps p = 0) (hq : R_114.eps q = 0) :
    Deep (p * q) := by
  have hlam : (theta p).lam = 0 := by rw [lam_theta, hp]
  have hlamq : (theta q).lam = 0 := by rw [lam_theta, hq]
  refine ⟨by simp [hlam], fun k => by simp [hlam, hlamq], fun r s hr hs => ?_⟩
  refine ⟨R_114.quartic p q r s hp hq hr hs, ?_, ?_⟩
  · have h : r * (p * q) * s = r * p * q * s := by rw [mul_assoc r p q]
    rw [h, R_114.quartic r p q s hr hp hq hs]
  · have h : r * s * (p * q) = r * s * p * q := by rw [mul_assoc (r * s) p q]
    rw [h, R_114.quartic r s p q hr hs hp hq]

theorem Deep.smul (c : ZMod 2) {d : R_114} (hd : Deep d) : Deep (c • d) := by
  have : c • d = algebraMap (ZMod 2) R_114 c * d := (Algebra.smul_def c d)
  rw [this]
  exact Deep.mul_left _ hd

/-- **Every element of `R_114` is `λ + (linear) + (deep)`.** -/
theorem exists_decomp (u : R_114) :
    ∃ (l : ZMod 2) (x : Fin 7 → ZMod 2) (d : R_114),
      Deep d ∧ u = algebraMap (ZMod 2) R_114 l + Lc x + d := by
  obtain ⟨X, rfl⟩ := R_114.mk_surjective u
  induction X using FreeAlgebra.induction with
  | grade0 r =>
      refine ⟨r, 0, 0, Deep.zero, ?_⟩
      rw [AlgHom.commutes]
      simp
  | grade1 i =>
      refine ⟨0, fun k => if k = i then 1 else 0, 0, Deep.zero, ?_⟩
      rw [Lc_single]
      simp [DartLean.R_114.W.gen]
  | add X Y hX hY =>
      obtain ⟨l₁, x₁, d₁, hd₁, e₁⟩ := hX
      obtain ⟨l₂, x₂, d₂, hd₂, e₂⟩ := hY
      refine ⟨l₁ + l₂, x₁ + x₂, d₁ + d₂, hd₁.add hd₂, ?_⟩
      rw [map_add, e₁, e₂, Lc_add, map_add]
      abel
  | mul X Y hX hY =>
      obtain ⟨l₁, x₁, d₁, hd₁, e₁⟩ := hX
      obtain ⟨l₂, x₂, d₂, hd₂, e₂⟩ := hY
      refine ⟨l₁ * l₂, l₁ • x₂ + l₂ • x₁,
        algebraMap (ZMod 2) R_114 l₁ * d₂ + Lc x₁ * Lc x₂ + Lc x₁ * d₂
          + d₁ * algebraMap (ZMod 2) R_114 l₂ + d₁ * Lc x₂ + d₁ * d₂, ?_, ?_⟩
      · exact ((((Deep.mul_left _ hd₂).add (Deep.of_mul (eps_Lc _) (eps_Lc _))).add
          (Deep.mul_left _ hd₂)).add (hd₁.mul_right _)).add (hd₁.mul_right _)
          |>.add (hd₁.mul_right _)
      · rw [map_mul, e₁, e₂]
        have hLa : algebraMap (ZMod 2) R_114 l₁ * Lc x₂ = Lc (l₁ • x₂) := by
          rw [← Algebra.smul_def, Lc, Lc, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; rfl
        have hLb : Lc x₁ * algebraMap (ZMod 2) R_114 l₂ = Lc (l₂ • x₁) := by
          rw [← Algebra.commutes, ← Algebra.smul_def, Lc, Lc, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; rfl
        rw [Lc_add, ← hLa, ← hLb, map_mul]
        noncomm_ring

end R_114T

end DartLean
