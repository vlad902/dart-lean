module

public import DartLean.Slop.RingTheorems.T_101780
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_97.Def

@[expose] public section

/-! # The radical of a Baer semipotent ring with left T-nilpotent radical is nilpotent

Let `R` be Baer and semipotent with left T-nilpotent Jacobson radical `J`. If `J` is not
nilpotent, the annihilators `ℓ(J^n)` form a strictly increasing chain (`powerAnn_strict`), and
Baerness gives the nested idempotents `e n` and the glued element `a` of the ideal `D` of
zero-diagonal elements whose powers have nonzero extreme entries
(`BaerMax.Flag.exists_pow_entry`, the construction behind `T_101780`).

Let `L = ⋃ ℓ(J^n)` and `Re = ℓ(r(L))` (Baer). Put `a' = e a`. Since every `e n` lies in `Re`,
`e n a' = e n a` and by induction `e n a'^k = e n a^k`, so the extreme entries of `a^k` show
`a'` is not nilpotent. If `a' ∈ J` this contradicts T-nilpotence. Otherwise semipotence gives a
nonzero idempotent `f ∈ a' R ⊆ D ∩ eR`. A nonzero idempotent of `D` is impossible: `f ∈ D^k`
for all `k` forces `e n f = 0` for all `n`, so `L f = 0`, so `e f = 0`, so `f = e f = 0`.

No published source for this implication is known.
-/

namespace DartLean

open BaerMax

universe u

variable {R : Type u} [Ring R]

/-- A Baer semipotent ring with left T-nilpotent Jacobson radical has nilpotent Jacobson
radical. -/
@[dart_ring_theorem]
theorem T_101781 : P_7 R ∧ P_48 R ∧ P_97.left R → P_21 R := by
  rintro ⟨hBaer, hSemi, hT⟩
  change IsNilpotent (Ring.jacobson R)
  by_contra hn
  obtain ⟨F, hF⟩ := exists_flag hBaer (Ring.jacobson R)
  obtain ⟨a, ha, hentry⟩ :=
    F.exists_pow_entry hBaer hF (powerAnn_strict hT hn)
  let Lset : Set R := {x | ∃ n, x ∈ powerAnn (Ring.jacobson R) n}
  obtain ⟨_, hC⟩ := hBaer (rightAnnihilator Lset : Set R)
  obtain ⟨e, he, hefix⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hC
  have hLe : ∀ x ∈ Lset, x * e = x := fun x hx =>
    (hefix x).mp (subset_leftAnnihilator_rightAnnihilator Lset hx)
  have hen : ∀ n, F.e n * e = F.e n := fun n =>
    hLe _ ⟨n, (hF n _).mpr (F.nested n n le_rfl).1⟩
  have hpe : ∀ y, (∀ x ∈ Lset, x * y = 0) → e * y = 0 := fun y hy =>
    (mem_leftAnnihilator.mp ((hefix e).mpr he.eq)) y (mem_rightAnnihilator.mpr hy)
  have he0 : F.e 0 = 0 := by
    have h : F.e 0 ∈ powerAnn (Ring.jacobson R) 0 := (hF 0 _).mpr (F.nested 0 0 le_rfl).1
    simpa using h 1 (by rw [SetLike.mem_coe, Submodule.pow_zero, Ideal.one_eq_top]; trivial)
  -- a nonzero idempotent cannot lie in the zero-diagonal ideal
  have hkill : ∀ p : R, IsIdempotentElem p → p ∈ F.diagonalKernel → e * p = 0 := by
    intro p hp hpD
    have hnk : ∀ n, F.e n * p = 0 := by
      intro n
      cases n with
      | zero => simp [he0]
      | succ k =>
        have hmem : p ∈ F.diagonalKernel ^ (k + 1) := by
          rw [← hp.pow_succ_eq k]
          exact Ideal.pow_mem_pow hpD _
        have h := F.pow_drops (i := 0) hmem
        simpa [he0] using h.symm
    apply hpe
    rintro x ⟨n, hx⟩
    rw [← (hF n x).mp hx, mul_assoc, hnk n, mul_zero]
  -- `e a` has the same extreme entries as `a`
  have hC : ∀ k n, F.e n * (e * a) ^ k = F.e n * a ^ k := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      calc F.e n * (e * a) ^ (k + 1) = F.e n * ((e * a) * (e * a) ^ k) := by rw [pow_succ']
        _ = (F.e n * e) * a * (e * a) ^ k := by simp only [mul_assoc]
        _ = (F.e n * a * F.e n) * (e * a) ^ k := by rw [hen, F.semicentral n a]
        _ = F.e n * a * (F.e n * (e * a) ^ k) := by simp only [mul_assoc]
        _ = F.e n * a * (F.e n * a ^ k) := by rw [ih]
        _ = (F.e n * a * F.e n) * a ^ k := by simp only [mul_assoc]
        _ = F.e n * a ^ (k + 1) := by rw [F.semicentral n a, pow_succ', mul_assoc]
  have hnn : ∀ k : ℕ, (e * a) ^ (k + 1) ≠ 0 := by
    intro k hk
    obtain ⟨i, hi⟩ := hentry k
    apply hi
    have hz : ∀ n, F.e n * a ^ (k + 1) = 0 := fun n => by rw [← hC, hk, mul_zero]
    have h0 : F.layer (i + (k + 1)) * a ^ (k + 1) = 0 := by
      simp only [Flag.layer, sub_mul, hz, sub_zero]
    rw [h0, zero_mul]
  have haD : e * a ∈ F.diagonalKernel := Ideal.mul_mem_left _ _ ha
  by_cases hJ : e * a ∈ Ring.jacobson R
  · obtain ⟨n, hn'⟩ := hT (fun _ => e * a) (fun _ => hJ)
    apply hnn n
    rw [pow_succ']
    simpa [List.ofFn_const, List.prod_replicate] using hn'
  · obtain ⟨u, hu, huidem, hu0⟩ := hSemi (Ideal.span {e * a}) (fun hle => hJ
      (hle (Ideal.mem_span_singleton_self _)))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu
    rw [smul_eq_mul] at hr
    have huu : u * u = u := huidem.eq
    set f := e * a * u * r with hf
    have hff : f * f = f := by
      calc f * f = e * a * u * (r * (e * a)) * u * r := by simp only [hf, mul_assoc]
        _ = e * a * (u * u * u) * r := by rw [hr]; simp only [mul_assoc]
        _ = f := by rw [huu, huu]
    have hf0 : f ≠ 0 := by
      intro h0
      apply hu0
      calc u = u * u * u := by rw [huu, huu]
        _ = r * (e * a) * u * (r * (e * a)) := by rw [hr]
        _ = r * f * (e * a) := by simp only [hf, mul_assoc]
        _ = 0 := by rw [h0]; simp
    have hfD : f ∈ F.diagonalKernel := by
      rw [show f = (e * a) * (u * r) by simp only [hf, mul_assoc]]
      exact Ideal.mul_mem_right _ _ haD
    have hfe : e * f = f := by
      calc e * f = (e * e) * a * u * r := by simp only [hf, mul_assoc]
        _ = f := by rw [he.eq]
    exact hf0 (by rw [← hfe]; exact hkill f hff hfD)

end DartLean
