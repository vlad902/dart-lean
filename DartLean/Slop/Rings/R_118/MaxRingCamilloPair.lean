module

public import DartLean.Slop.Socle.MaxRingCentralRegular

@[expose] public section

/-!
# Camillo's two-element test, `a = b = t` (left-handed, no overring)

V. P. Camillo, *On some rings whose modules have maximal submodules*, Proc. Amer. Math. Soc. **50**
(1975) 97–100, Prop. 2, in the form: if `R t` is a maximal left ideal, `t` is right regular, and
`1 ∉ t R + R t`, then `R` is not a left max ring.

Camillo works inside a ring of quotients `Q` where `t` is invertible; here `Q` is replaced by the
colimit `⋃ₙ R t⁻ⁿ = lim→ (R --·t--> R --·t--> ⋯)` of `DartLean/Slop/Socle/MaxRingPrincipal.lean`
(`MaxRingPrincipal.Colim`), so no Ore condition is needed.

Proof.  Let `V = Colim t / R t⁰` with generators `vₙ` (`t vₙ₊₁ = vₙ`, `v₀ = 0`); `V ≠ 0` since
`v₁ ∈ R v₀` would give `x t = 1`.  Let `P` be a maximal submodule, and `m` with `vₘ ∈ P`,
`vₘ₊₁ ∉ P`; put `w = vₘ₊₂`, so `t w ∉ P`, `t² w ∈ P`.  Maximality gives `(1 - u t) w ∈ P`, hence
`(t (1 - u t)) w = ((1 - t u) t) w ∈ P`.  If `1 - t u ∈ R t` then `1 ∈ t R + R t`; otherwise
`a (1 - t u) + b t = 1` and `t w = a ((1 - t u) t) w + b (t t w) ∈ P`.  So every `vₙ ∈ P`, `P = V`.
-/

universe u

namespace DartLean

namespace R_118

open MaxRingPrincipal

variable {R : Type u} [Ring R]

/-- **Camillo's two-element test** (Proc. AMS 50 (1975), Prop. 2, with `a = b = t`), left-handed:
if `t` is right regular, `R t` is a maximal left ideal (every `x ∉ R t` has `a x + b t = 1`), and
`1 ∉ t R + R t`, then `R` is not a left max ring. -/
theorem not_P_148_left {t : R} (hreg : ∀ x : R, x * t = 0 → x = 0)
    (hmaxl : ∀ x : R, (¬ ∃ q : R, x = q * t) → ∃ a b : R, a * x + b * t = 1)
    (hne : ∀ x y : R, t * x + y * t ≠ 1) : ¬ P_148.left R := by
  classical
  intro hmax
  set N : Submodule R (Colim t) := Submodule.span R {Colim.gen t 0} with hN_def
  have hN : N ≠ ⊤ := by
    intro hN
    have h1 : Colim.gen t 1 ∈ N := hN ▸ Submodule.mem_top
    rw [hN_def, Submodule.mem_span_singleton] at h1
    obtain ⟨x, hx⟩ := h1
    have h2 : Colim.of t 1 (x * t) = Colim.of t 0 x := by
      have hs : sysMap t 0 1 (Nat.zero_le 1) x = x * t := by simp
      rw [← hs]
      exact Module.DirectLimit.of_f
    have h3 : Colim.of t 1 (x * t) = Colim.of t 1 1 := by
      rw [h2, ← Colim.smul_gen, hx, Colim.gen]
    obtain ⟨j, hj1, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq h3
    simp only [sysMap_apply] at hj
    have hxt : x * t = 1 := MaxRingCentralRegular.pow_cancel hreg _ hj
    exact hne 0 x (by rw [mul_zero, zero_add, hxt])
  have hnt : Nontrivial (Colim t ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
  obtain ⟨P, hP⟩ := hmax (Colim t ⧸ N) hnt
  set v : ℕ → (Colim t ⧸ N) := fun n => N.mkQ (Colim.gen t n) with hv_def
  have hv0 : v 0 ∈ P := by
    have hz : v 0 = 0 := by
      simp only [hv_def, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self _)
    rw [hz]; exact P.zero_mem
  have hvt : ∀ n, t • v (n + 1) = v n := by
    intro n
    rw [hv_def]
    simp only
    rw [← map_smul, Colim.smul_gen_succ]
  have hspan : ∀ z : Colim t ⧸ N, ∃ (n : ℕ) (x : R), x • v n = z := by
    intro z
    obtain ⟨w, rfl⟩ := N.mkQ_surjective z
    obtain ⟨n, x, hx⟩ := Colim.exists_gen t w
    exact ⟨n, x, by rw [hv_def]; simp only; rw [← map_smul, hx]⟩
  -- maximality of `P`: if `s • w ∉ P` then `(1 - u s) • w ∈ P` for some `u`
  have hgen : ∀ (s : R) (w : Colim t ⧸ N), s • w ∉ P → ∃ u : R, (1 - u * s) • w ∈ P := by
    intro s w hw
    have hsup : Submodule.span R {s • w} ⊔ P = ⊤ :=
      hP.2 _ (lt_of_le_of_ne le_sup_right fun hcon => hw (hcon ▸
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    have hmem : w ∈ Submodule.span R {s • w} ⊔ P := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨y, hy, p, hp, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨u, ?_⟩
    have : (1 - u * s) • w = p := by
      rw [sub_smul, one_smul, mul_smul]
      nth_rewrite 1 [← hsum]
      abel
    rw [this]; exact hp
  have hall : ∀ n, v n ∈ P := by
    intro n
    induction n with
    | zero => exact hv0
    | succ m hvm =>
      by_contra hn
      have htw : t • v (m + 2) ∉ P := by rw [hvt]; exact hn
      have httw : (t * t) • v (m + 2) ∈ P := by rw [mul_smul, hvt, hvt]; exact hvm
      obtain ⟨u, hu⟩ := hgen t (v (m + 2)) htw
      have hxt : ((1 - t * u) * t) • v (m + 2) ∈ P := by
        have e : (1 - t * u) * t = t * (1 - u * t) := by noncomm_ring
        rw [e, mul_smul]
        exact P.smul_mem t hu
      by_cases hx : ∃ q : R, 1 - t * u = q * t
      · obtain ⟨q, hq⟩ := hx
        exact hne u q (by rw [← hq]; abel)
      · obtain ⟨a, b, hab⟩ := hmaxl _ hx
        refine htw ?_
        have e : t • v (m + 2) = a • (((1 - t * u) * t) • v (m + 2)) + b • ((t * t) • v (m + 2)) := by
          rw [smul_smul, smul_smul, ← add_smul, ← mul_assoc, ← mul_assoc, ← add_mul, hab, one_mul]
        rw [e]
        exact P.add_mem (P.smul_mem a hxt) (P.smul_mem b httw)
  refine hP.1 (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨n, x, hx⟩ := hspan z
  exact hx ▸ P.smul_mem x (hall n)

end R_118

end DartLean
