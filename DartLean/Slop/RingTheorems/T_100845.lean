module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_78.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100845` — subdirectly irreducible ∧ FPF ⟹ finitely cogenerated

**Proof** (left-handed).  Let `R` be subdirectly irreducible with heart `H` and left FPF; fix
`0 ≠ h ∈ H`.
1. By Zorn there is a left ideal `L` maximal among those not containing `h`.
2. `M = R / L` is cyclic.  It is faithful: `{r | r R ⊆ L}` is a two-sided ideal; if nonzero it
   contains `H ∋ h`, but `h ∉ L`.
3. Every nonzero submodule `K / L` of `M` contains `h + L` (maximality of `L`), so `M` is finitely
   cogenerated: a family of submodules with zero intersection must contain `0`.
4. Left FPF: `M` is a generator, so `Mⁿ ↠ R`; this splits, so `R ↪ Mⁿ`.  A finite direct sum of
   finitely cogenerated modules is finitely cogenerated (`P78.fc_pi`), and so is a submodule
   (`IsFinitelyCogenerated.submodule`).  Hence `_R R` is finitely cogenerated.

Citation: none found (Faith–Page, *FPF Ring Theory*, LMS Lecture Note Ser. 88 (1984) and Faith,
*Rings and Things and a Fine Array of Twentieth Century Associative Algebra* (1999) contain no
statement about subdirectly irreducible FPF rings; DaRT's publications were searched as well);
the proof is elementary.
-/

namespace SIFPF

variable {R : Type u} [Ring R]

/-- **Subdirectly irreducible ∧ left FPF ⟹ left finitely cogenerated.** -/
theorem P_103_left (h178 : P_178 R) (h79 : P_79.left R) : P_103.left R := by
  classical
  obtain ⟨I, hI0, hImin⟩ := h178
  obtain ⟨h, hhI, hh0⟩ : ∃ h ∈ I, h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI0 (TwoSidedIdeal.ext fun x => ⟨fun hx => by
      rw [hcon x hx]; exact zero_mem _, fun hx => by
      rw [TwoSidedIdeal.mem_bot] at hx; rw [hx]; exact zero_mem _⟩)
  -- Step 1: a left ideal maximal among those avoiding `h`.
  obtain ⟨L, -, hLmax⟩ := zorn_le_nonempty₀ {L : Ideal R | h ∉ L}
    (fun c hcs hc y hy => ⟨sSup c, fun hmem => by
      obtain ⟨z, hzc, hz⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hmem
      exact hcs hzc hz, fun z hz => le_sSup hz⟩) ⊥ (fun hb => hh0 ((Submodule.mem_bot R).mp hb))
  have hhL : h ∉ L := hLmax.1
  have hmax : ∀ K : Ideal R, L ≤ K → h ∉ K → K ≤ L := fun K hLK hK => hLmax.2 hK hLK
  -- Step 2: `R ⧸ L` is faithful.
  have hfaith : FaithfulSMul R (R ⧸ L) := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {r | ∀ x, r * x ∈ L}
      (fun x => by rw [zero_mul]; exact L.zero_mem)
      (fun ha hb x => by rw [add_mul]; exact L.add_mem (ha x) (hb x))
      (fun ha x => by rw [neg_mul]; exact L.neg_mem (ha x))
      (fun {a b} hb x => by rw [mul_assoc]; exact L.smul_mem a (hb x))
      (fun {a b} ha x => by rw [mul_assoc]; exact ha (b * x))
    have hJ : J = ⊥ := by
      by_contra hJ
      have : h ∈ J := hImin J hJ hhI
      have h1 : h * 1 ∈ L := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ h).mp this 1
      rw [mul_one] at h1
      exact hhL h1
    have hmem : r₁ - r₂ ∈ J := by
      refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun x => ?_
      have := hr (Submodule.Quotient.mk x)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq] at this
      simpa [smul_eq_mul, sub_mul] using this
    rw [hJ, TwoSidedIdeal.mem_bot, sub_eq_zero] at hmem
    exact hmem
  -- Step 3: `R ⧸ L` is finitely cogenerated.
  have hsub : ∀ K : Submodule R (R ⧸ L), K ≠ ⊥ → Submodule.Quotient.mk h ∈ K := by
    intro K hK
    obtain ⟨m, hmK, hm0⟩ := (Submodule.ne_bot_iff K).mp hK
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L m
    by_contra hhK
    have hle : L ≤ K.comap L.mkQ := fun x hx => by
      change Submodule.Quotient.mk x ∈ K
      rw [(Submodule.Quotient.mk_eq_zero L).mpr hx]
      exact K.zero_mem
    have := hmax _ hle hhK (show z ∈ K.comap L.mkQ from hmK)
    exact hm0 ((Submodule.Quotient.mk_eq_zero L).mpr this)
  have hfcM : IsFinitelyCogenerated R (R ⧸ L) := by
    intro ι N hN
    by_cases hex : ∃ i, N i = ⊥
    · obtain ⟨i, hi⟩ := hex
      exact ⟨{i}, by simpa using hi⟩
    · push Not at hex
      exfalso
      have : Submodule.Quotient.mk h ∈ ⨅ i, N i :=
        Submodule.mem_iInf _ |>.mpr fun i => hsub (N i) (hex i)
      rw [hN, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at this
      exact hhL this
  -- Step 4: `R` embeds in `(R ⧸ L)ⁿ`.
  obtain ⟨n, f, hf⟩ := h79 (R ⧸ L) inferInstance hfaith
  obtain ⟨v, hv⟩ := hf 1
  let g : R →ₗ[R] (Fin n → R ⧸ L) := LinearMap.toSpanSingleton R _ v
  have hg : Function.Injective g := by
    intro r s hrs
    have key : ∀ t : R, f (g t) = t := fun t => by
      simp [g, LinearMap.toSpanSingleton_apply, map_smul, hv]
    rw [← key r, ← key s, hrs]
  have hpi := P78.fc_pi hfcM n
  exact (P_103_left_iff_isFinitelyCogenerated R).mpr
    (P78.fc_ofLinearEquiv (LinearEquiv.ofInjective g hg).symm
      (hpi.submodule (LinearMap.range g)))

end SIFPF

variable {R : Type u} [Ring R]

/-- **T_100845** (matching `T_100845/LOG.yaml`, side codes `0:178 ∧ 2:79 ⟹ 2:103`):
*subdirectly irreducible ∧ left FPF ⟹ left finitely cogenerated.* -/
@[dart_ring_theorem]
theorem T_100845 : P_178 R ∧ P_79.left R → P_103.left R :=
  fun ⟨h178, h79⟩ => SIFPF.P_103_left h178 h79

/-- **T_100845, right-handed mirror** (side codes `0:178 ∧ 3:79 ⟹ 3:103`). -/
theorem T_100845_right : P_178 R ∧ P_79.right R → P_103.right R :=
  fun ⟨h178, h79⟩ => SIFPF.P_103_left (R := Rᵐᵒᵖ) (P_178.symmetric h178) h79

end DartLean
