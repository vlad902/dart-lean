module

public import DartLean.Slop.FPF.DivisibleLattice
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.PIRPrimaryOre.Twist
public import DartLean.Slop.RingProperties.P_79.Def

@[expose] public section

/-! # A primary, non-prime, left PIR that is right FPF is left Artinian

Engine of `T_101385` (left PIR ∧ right FPF ⟹ right PIR), non-prime primary factors.  Let `B` be a
left principal ideal ring with a nonzero nilpotent two-sided ideal `W` such that `A = B ⧸ W` is
prime, and suppose `B` is **right** FPF.  Then every regular element of `A` is a unit, so `A` is
semisimple (Goldie) and `B` is left Artinian (`isArtinianRing_of_P_79_right`).

* `mem_of_mul_mem` — Jategaonkar, *Left Principal Ideal Rings*, LNM 123 (1970), II.5.1 modulo a
  two-sided `J ⊆ W`: if `c` is regular modulo `W`, then `y c ∈ J` forces `y ∈ J` (5.1 in `B ⧸ J`).
* The top power `T = Wᵏ ≠ 0` (`T W = 0`) is a right `A`-module on which every regular element
  acts bijectively (5.1 gives `W ⊆ B c`, and the previous item).
* If some regular element of `A` were not a unit, `DivisibleLattice.exists_lattice` gives a
  `D`-stable `L ⊆ T` containing no nonzero `Q`-submodule and spanning `T` over `Q`.  Every
  two-sided ideal of `B` inside `L` is such a submodule (`mem_of_mul_mem`), so the cyclic right
  module `B ⧸ L` is faithful, and right FPF gives `1 = ∑ yₖ xₖ` with `yₖ L = 0`.  Left
  multiplication by `yₖ` commutes with the right action, so `yₖ T = 0`, whence `T = 0`.

The argument uses the semisimple decomposition of `T` over the classical quotient ring of `A`.
-/

namespace DartLean

namespace LPIRFPFPrimary

universe u

open MulOpposite

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B]

/-- **Jategaonkar II.5.1 modulo a two-sided ideal `J ⊆ W`.** -/
theorem mem_of_mul_mem (W : Ideal B) [W.IsTwoSided] {t : ℕ} (ht : W ^ t = ⊥)
    (J : Ideal B) [J.IsTwoSided] (hJW : J ≤ W) {c : B}
    (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (B ⧸ W)) (y : B) (hy : y * c ∈ J) : y ∈ J := by
  set π := Ideal.Quotient.mk J
  have : IsPrincipalIdealRing (B ⧸ J) :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  set P : Ideal (B ⧸ J) := W.map π
  have hmemP : ∀ z : B, π z ∈ P ↔ z ∈ W := by
    intro z
    refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem π h⟩
    obtain ⟨p, hp, hpz⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h
    have hpz' : p - z ∈ J := Ideal.Quotient.eq.mp hpz
    have := sub_mem hp (hJW hpz')
    rwa [sub_sub_cancel] at this
  have hPt : P ^ t = ⊥ := by
    refine le_bot_iff.mp ((PIRSimpleInjective.map_pow_le_of_surjective π
      Ideal.Quotient.mk_surjective W t).trans ?_)
    rw [ht, Ideal.map_bot]
  have hreg : NilRank.IsRegMod W c := NilRank.isRegMod_iff.mpr hc
  have hreg' : NilRank.IsRegMod P (π c) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_mul, hmemP] at hx
      exact (hmemP x).mpr (hreg.1 x hx)
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_mul, hmemP] at hx
      exact (hmemP x).mpr (hreg.2 x hx)
  obtain ⟨-, h0⟩ := PIRPrimaryOre.le_span_and_mul_eq_zero P hPt (NilRank.isRegMod_iff.mp hreg')
  have := h0 (π y) (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

/-- **A primary left PIR with nonzero nilpotent radical that is right FPF is left Artinian.**
`W` is a nonzero nilpotent two-sided ideal with `B ⧸ W` prime. -/
theorem isArtinianRing_of_P_79_right (hfpf : P_79.{u}.right B) (W : Ideal B) [W.IsTwoSided]
    {t : ℕ} (ht : W ^ t = ⊥) (hW : W ≠ ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) : IsArtinianRing B := by
  classical
  have hNT : Nontrivial B := by
    obtain ⟨w, -, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨⟨w, 0, hw0⟩⟩
  -- the last nonzero power `T = Wᵏ = B a`
  have hex : ∃ k, W ^ (k + 1) = ⊥ := ⟨t, by rw [Submodule.pow_succ, ht, Submodule.bot_mul]⟩
  set k := Nat.find hex with hkdef
  have hk : W ^ (k + 1) = ⊥ := Nat.find_spec hex
  have hk0 : W ^ k ≠ ⊥ := by
    intro h
    rcases Nat.eq_zero_or_pos k with hz | hpos
    · rw [hz, Submodule.pow_zero, Ideal.one_eq_top] at h
      exact hW (eq_bot_iff.mpr (h ▸ le_top))
    · exact Nat.find_min hex (show k - 1 < k by omega)
        (by rw [show k - 1 + 1 = k by omega]; exact h)
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hz | hpos
    · exfalso
      apply hW
      have := hk
      rwa [hz, zero_add, Submodule.pow_one] at this
    · exact hpos
  set T : Ideal B := W ^ k with hTdef
  have hTW : T ≤ W := by
    have := Ideal.pow_le_self (I := W) (Nat.pos_iff_ne_zero.mp hkpos)
    exact this
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal T).principal
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hk0 (by rw [ha]; simp)
  have haT : a ∈ T := ha ▸ Ideal.mem_span_singleton_self a
  have hTmulW : ∀ x ∈ T, ∀ w ∈ W, x * w = 0 := by
    intro x hx w hw
    have : x * w ∈ W ^ (k + 1) := by
      rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul hx hw
    rwa [hk, Submodule.mem_bot] at this
  have hTr : ∀ x ∈ T, ∀ r : B, x * r ∈ T := fun x hx r => Ideal.mul_mem_right r T hx
  -- the quotient `A = B ⧸ W`
  have hNoeth : IsNoetherianRing (B ⧸ W) := NilRank.isNoetherianRing_quotient' (N := W)
  have hprimeD : ∀ x y : B ⧸ W, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
    intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    exact hprime x y fun r ↦ Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa only [map_mul] using h (Ideal.Quotient.mk W r))
  -- the right action of `A` on `T`
  let rm : B → (T →ₗ[B] T) := fun b =>
    { toFun := fun x => ⟨x.val * b, hTr _ x.property b⟩
      map_add' := fun x y => Subtype.ext (add_mul _ _ _)
      map_smul' := fun c x => Subtype.ext (by simp [mul_assoc]) }
  have hrm : ∀ b (x : T), (rm b x : B) = x * b := fun _ _ => rfl
  let ρB : B →+* (Module.End B T)ᵐᵒᵖ :=
    { toFun := fun b => op (rm b)
      map_one' := by apply unop_injective; ext x; simp [hrm]
      map_mul' := fun x y => by apply unop_injective; ext z; simp [hrm, mul_assoc]
      map_zero' := by apply unop_injective; ext x; simp [hrm]
      map_add' := fun x y => by apply unop_injective; ext z; simp [hrm, mul_add] }
  have hWker : ∀ w ∈ W, ρB w = 0 := by
    intro w hw
    apply unop_injective
    ext x
    change (x : B) * w = 0
    exact hTmulW x x.property w hw
  let ρ : B ⧸ W →+* (Module.End B T)ᵐᵒᵖ := Ideal.Quotient.lift W ρB hWker
  have hρ : ∀ b (x : T), ((ρ (Ideal.Quotient.mk W b)).unop x : B) = x * b := by
    intro b x
    simp only [ρ, Ideal.Quotient.lift_mk]
    rfl
  -- regular elements act bijectively
  have hbij : ∀ c ∈ nonZeroDivisors (B ⧸ W), Function.Bijective (ρ c).unop := by
    intro c hc
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨hWc, hl⟩ := PIRPrimaryOre.le_span_and_mul_eq_zero W ht hc
    refine ⟨fun x y hxy => Subtype.ext ?_, fun x => ?_⟩
    · have h := congrArg Subtype.val hxy
      rw [hρ, hρ] at h
      exact sub_eq_zero.mp (hl _ (by rw [sub_mul, h, sub_self]))
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hWc (hTW x.property))
      have hyT : y ∈ T := mem_of_mul_mem W ht T hTW hc y (hy ▸ x.property)
      exact ⟨⟨y, hyT⟩, Subtype.ext (by rw [hρ]; exact hy)⟩
  -- every regular element of `A` is a unit
  have hunits : ∀ c ∈ nonZeroDivisors (B ⧸ W), IsUnit c := by
    by_contra! hnu
    obtain ⟨L, hLρ, hLcore, hLspan⟩ := DivisibleLattice.exists_lattice hprimeD ρ hbij hnu
    -- the right ideal `L` of `B`
    let L' : Ideal Bᵐᵒᵖ :=
      { carrier := {z | ∃ h : z.unop ∈ T, (⟨z.unop, h⟩ : T) ∈ L}
        add_mem' := fun {x y} hx hy => by
          obtain ⟨hxT, hxL⟩ := hx
          obtain ⟨hyT, hyL⟩ := hy
          exact ⟨T.add_mem hxT hyT, L.add_mem hxL hyL⟩
        zero_mem' := ⟨T.zero_mem, L.zero_mem⟩
        smul_mem' := fun r x hx => by
          obtain ⟨hxT, hxL⟩ := hx
          refine ⟨hTr _ hxT r.unop, ?_⟩
          have := hLρ (Ideal.Quotient.mk W r.unop) _ hxL
          convert this using 1
          exact Subtype.ext (by rw [hρ]; rfl) }
    -- `B ⧸ L` is faithful: a two-sided ideal inside `L` is a `Q`-submodule
    have hcore : ∀ x : Bᵐᵒᵖ, (∀ s, x * s ∈ L') → x = 0 := by
      intro x hx
      let J : Ideal B :=
        { carrier := {w | ∀ b b' : B, ∃ h : b * w * b' ∈ T, (⟨b * w * b', h⟩ : T) ∈ L}
          add_mem' := fun {w₁ w₂} h₁ h₂ b b' => by
            obtain ⟨hT₁, hL₁⟩ := h₁ b b'
            obtain ⟨hT₂, hL₂⟩ := h₂ b b'
            refine ⟨by rw [mul_add, add_mul]; exact T.add_mem hT₁ hT₂, ?_⟩
            convert L.add_mem hL₁ hL₂ using 1
            exact Subtype.ext (by simp [mul_add, add_mul])
          zero_mem' := fun b b' => ⟨by simp, by convert L.zero_mem using 1; exact Subtype.ext (by simp)⟩
          smul_mem' := fun r w hw b b' => by
            obtain ⟨hT, hL⟩ := hw (b * r) b'
            exact ⟨by simpa [mul_assoc] using hT, by convert hL using 1; exact Subtype.ext (by
              simp [mul_assoc])⟩ }
      have hJ2 : J.IsTwoSided := ⟨fun {w} r hw b b' => by
        obtain ⟨hT, hL⟩ := hw b (r * b')
        exact ⟨by simpa [mul_assoc] using hT, by convert hL using 1; exact Subtype.ext (by
          simp [mul_assoc])⟩⟩
      have hJT : ∀ w ∈ J, w ∈ T := fun w hw => by simpa using (hw 1 1).1
      have hJL : ∀ w (hw : w ∈ J), (⟨w, hJT w hw⟩ : T) ∈ L := fun w hw => by
        obtain ⟨h, hL⟩ := hw 1 1
        convert hL using 1
        exact Subtype.ext (by simp)
      let X : AddSubgroup T :=
        { carrier := {z | (z : B) ∈ J}
          add_mem' := fun {x y} hx hy => J.add_mem hx hy
          zero_mem' := J.zero_mem
          neg_mem' := fun {x} hx => J.neg_mem hx }
      have hXbot := hLcore X (fun z hz => by
          have := hJL z hz
          simpa using this)
        (fun d z hz => by
          obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
          change ((ρ (Ideal.Quotient.mk W d)).unop z : B) ∈ J
          rw [hρ]
          exact hJ2.mul_mem_of_left d hz)
        (fun c hc z hz => by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨hWc, -⟩ := PIRPrimaryOre.le_span_and_mul_eq_zero W ht hc
          obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hWc (hTW (hJT _ hz)))
          have hyJ : y ∈ J := mem_of_mul_mem W ht J (fun w hw => hTW (hJT w hw)) hc y
            (by rw [hy]; exact hz)
          exact ⟨⟨y, hJT y hyJ⟩, hyJ, Subtype.ext (by rw [hρ]; exact hy)⟩)
      have hxJ : x.unop ∈ J := by
        intro b b'
        obtain ⟨hT, hL⟩ := hx (op b)
        refine ⟨?_, ?_⟩
        · simpa [mul_assoc] using hTr _ hT b'
        · have := hLρ (Ideal.Quotient.mk W b') _ hL
          convert this using 1
          exact Subtype.ext (by rw [hρ]; simp)
      have : (⟨x.unop, hJT _ hxJ⟩ : T) ∈ X := hxJ
      rw [hXbot, AddSubgroup.mem_bot] at this
      have := congrArg Subtype.val this
      simpa using this
    -- the FPF test
    obtain ⟨n, xs, ys, hys, hsum⟩ := FPFSocle.exists_one_eq_sum (R := Bᵐᵒᵖ) hfpf L' hcore
    have hkill : ∀ i, ∀ z ∈ T, (ys i).unop * z = 0 := by
      intro i z₀ hz₀
      let f : T →+ T :=
        { toFun := fun z => ⟨(ys i).unop * z, T.mul_mem_left _ z.property⟩
          map_zero' := Subtype.ext (by simp)
          map_add' := fun z w => Subtype.ext (by simp [mul_add]) }
      have hf : ∀ d (z : T), f ((ρ d).unop z) = (ρ d).unop (f z) := by
        intro d z
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
        refine Subtype.ext ?_
        change (ys i).unop * ((ρ (Ideal.Quotient.mk W d)).unop z : B) =
          ((ρ (Ideal.Quotient.mk W d)).unop (f z) : B)
        rw [hρ, hρ]
        change (ys i).unop * (z * d) = (ys i).unop * z * d
        rw [mul_assoc]
      have hfL : ∀ z ∈ L, f z = 0 := by
        intro z hz
        have hzL' : op (z : B) ∈ L' := ⟨z.property, by simpa using hz⟩
        have := hys i _ hzL'
        refine Subtype.ext ?_
        change (ys i).unop * (z : B) = 0
        simpa using congrArg unop this
      have := congrArg Subtype.val (hLspan f hf hfL ⟨z₀, hz₀⟩)
      simpa [f] using this
    apply ha0
    have h1 : (1 : B) = ∑ i, (ys i).unop * (xs i).unop := by
      have := congrArg unop hsum
      simpa using this.symm
    calc a = 1 * a := (one_mul a).symm
      _ = ∑ i, (ys i).unop * ((xs i).unop * a) := by
        rw [h1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = 0 := by
        exact Finset.sum_eq_zero fun i _ => hkill i _ (T.mul_mem_left _ haT)
  have hsemi := Goldie.semiprime_of_prime hprimeD
  have hwf : WellFoundedGT (Submodule (B ⧸ W) (B ⧸ W)) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing hNoeth
  have hss : IsSemisimpleRing (B ⧸ W) :=
    Goldie.isSemisimpleRing_of_forall_isUnit hsemi
      (Goldie.isLeftNonsingular_of_semiprime hsemi inferInstance)
      (hasFiniteUniformDimension_of_wellFoundedGT hwf) hunits
  exact PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient W ht hss

end LPIRFPFPrimary

end DartLean
