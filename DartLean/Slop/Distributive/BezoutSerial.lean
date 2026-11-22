module

public import DartLean.Slop.Divisibility.PIRSerial

@[expose] public section

universe u

namespace DartLean

/-! # Semiperfect left Bezout rings are left serial

`PIRSerial` proves that the submodules of `Re` form a chain for an idempotent `e` with simple top,
assuming `R` is a left principal ideal ring and `R/J` has finite length.  Its argument only asks
for *finitely generated* left ideals to be principal, so it runs verbatim over a left Bezout ring
(`IsBezout R`):

* `exists_span_eq_topKer` — for a finitely generated `P ≤ Re`, the left ideal `P ⊕ R(1-e)` is
  finitely generated, hence `= R t`, and the Chinese-remainder length count of
  `PIRSerial.exists_span_eq_topKer` shows that `P = R p` with `R p / J p` simple or zero;
* `chain_span` — two cyclic submodules `Ra, Rb ≤ Re` are comparable (`Ra + Rb = R p` with a
  simple top; elementwise Nakayama);
* `chain_of_le_span` — hence any two submodules of `Re` are comparable;
* `T_100836` — semiperfect ∧ left Bezout ⟹ left serial.

This is R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach (1991), 56.3
(b) ⟹ (a) (a left homo-serial ring is in particular left serial), proved without Morita theory.
-/

namespace BezoutSerial

open PIRSerial

variable {R : Type u} [Ring R] [IsBezout R]
  (hfin : Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤)
include hfin

/-- **Good generators** (`PIRSerial.exists_span_eq_topKer` over a left Bezout ring).  If `e` is an
idempotent with simple top, every finitely generated left ideal `P ≤ Re` has a generator `p`
whose top `R/L p` is simple or zero. -/
theorem exists_span_eq_topKer {e : R} (he : IsIdempotentElem e) (hmax : (topKernel R e).IsMaximal)
    {P : Ideal R} (hPfg : P.FG) (hP : P ≤ Ideal.span {e}) :
    ∃ p, P = Ideal.span {p} ∧ (topKer p = ⊤ ∨ (topKer p).IsMaximal) := by
  obtain ⟨t, ht⟩ := (IsBezout.isPrincipal_of_FG (P ⊔ Ideal.span {1 - e})
    (Submodule.FG.sup hPfg (Submodule.fg_span_singleton _))).principal
  have hT : ∀ x, x ∈ P ⊔ Ideal.span {1 - e} ↔ ∃ a, a * t = x := fun x => by
    rw [ht]; exact Ideal.mem_span_singleton'
  have hmulP : ∀ x ∈ P, x * e = x := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hP hx)
  set p := t * e with hpdef
  set q := t * (1 - e) with hqdef
  have htmem : t ∈ P ⊔ Ideal.span {1 - e} := (hT t).mpr ⟨1, one_mul t⟩
  obtain ⟨m, hm, c', hc', hmc⟩ := Submodule.mem_sup.mp htmem
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hc'
  have hpm : p = m := by
    rw [hpdef, ← hmc, add_mul, hmulP m hm, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero,
      add_zero]
  have hPp : P = Ideal.span {p} := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨a, hat⟩ := (hT x).mp (Submodule.mem_sup_left hx)
      exact Ideal.mem_span_singleton'.mpr ⟨a, by rw [hpdef, ← mul_assoc, hat, hmulP x hx]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, hpm]; exact hm
  refine ⟨p, hPp, eq_top_or_isMaximal_of_length_le_one ?_⟩
  obtain ⟨r, hr⟩ := (hT p).mp (Submodule.mem_sup_left (hpm ▸ hm))
  have hrp : r * p = p := by
    rw [hpdef, ← mul_assoc, hr, hpdef, mul_assoc, he.eq]
  have hrq : r * q = 0 := by
    rw [hqdef, ← mul_assoc, hr, hpdef, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
  obtain ⟨s, hs⟩ := (hT (1 - e)).mp (Submodule.mem_sup_right (Ideal.subset_span rfl))
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  have hsq : s * q = 1 - e := by rw [hqdef, ← mul_assoc, hs, he'.eq]
  have hqe : q * (1 - e) = q := by rw [hqdef, mul_assoc, he'.eq]
  have hsup : topKer p ⊔ topKer q = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : 1 - r ∈ topKer p :=
      mem_topKer_of_mul_eq_zero (by rw [sub_mul, one_mul, hrp, sub_self])
    have h2 : r ∈ topKer q := mem_topKer_of_mul_eq_zero hrq
    simpa using add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have h1 := length_add_le (jacobson_le_topKer p) (jacobson_le_topKer q) hsup
  have h2 := length_le_add (jacobson_le_topKer e) (jacobson_le_topKer (1 - e)) (topKer_inf_le e)
  have h3 : Module.length R (R ⧸ topKer e) = 1 := by
    rw [topKer_eq_topKernel he]
    have : IsSimpleModule R (R ⧸ topKernel R e) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
    exact Module.length_eq_one R _
  have h4 := length_le_of_mul hqe hsq
  have hqfin : Module.length R (R ⧸ topKer q) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_trans le_add_self h1)
  rw [h3] at h2
  have : Module.length R (R ⧸ topKer p) + Module.length R (R ⧸ topKer q) ≤
      1 + Module.length R (R ⧸ topKer q) :=
    h1.trans (h2.trans (by gcongr))
  exact (WithTop.add_le_add_iff_right hqfin).mp this

/-- **Cyclic submodules of `Re` are comparable** when `e` has a simple top (left Bezout, `R/J` of
finite length). -/
theorem chain_span {e : R} (he : IsIdempotentElem e) (hmax : (topKernel R e).IsMaximal)
    {a b : R} (ha : a ∈ Ideal.span {e}) (hb : b ∈ Ideal.span {e}) :
    Ideal.span {a} ≤ Ideal.span {b} ∨ Ideal.span {b} ≤ Ideal.span {a} := by
  set N : Ideal R := Ideal.span {a}
  set N' : Ideal R := Ideal.span {b}
  have hNfg : (N ⊔ N').FG := Submodule.FG.sup (Submodule.fg_span_singleton _)
    (Submodule.fg_span_singleton _)
  have hle : N ⊔ N' ≤ Ideal.span {e} := sup_le
    ((Ideal.span_singleton_le_iff_mem _).mpr ha) ((Ideal.span_singleton_le_iff_mem _).mpr hb)
  obtain ⟨p, hp, hL⟩ := exists_span_eq_topKer hfin he hmax hNfg hle
  have hpmem : p ∈ N ⊔ N' := hp ▸ Ideal.subset_span rfl
  obtain ⟨n, hn, n', hn', hnn⟩ := Submodule.mem_sup.mp hpmem
  have haN : a ∈ N := Ideal.mem_span_singleton_self a
  have hbN' : b ∈ N' := Ideal.mem_span_singleton_self b
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp
    (hp ▸ Submodule.mem_sup_left haN : a ∈ Ideal.span {p})
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp
    (hp ▸ Submodule.mem_sup_right hbN' : b ∈ Ideal.span {p})
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hn
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hn'
  -- `p = (x u + y v) p`
  have hrel : (1 - (x * u + y * v)) ∈ topKer p := mem_topKer_of_mul_eq_zero (by
    rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, hu, hv, hnn, sub_self])
  -- if `w ∉ topKer p` then `p ∈ R (w p)`
  have key : ∀ w, w ∉ topKer p → (topKer p).IsMaximal → p ∈ Ideal.span {w * p} := by
    intro w hw hmx
    have h1 : (1 : R) ∈ topKer p ⊔ Ideal.span {w} :=
      (Ideal.isMaximal_iff.mp hmx).2 _ w le_sup_left hw
        (Submodule.mem_sup_right (Ideal.subset_span rfl))
    obtain ⟨l, hl, z, hz, hlz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨j, hj, hjl⟩ := hl
    obtain ⟨g, hg⟩ := DartLean.isUnit_one_sub_of_mem_jacobson hj
    have : (g : R) * p = c * (w * p) := by
      rw [hg, sub_mul, one_mul, ← hjl, sub_eq_iff_eq_add, ← mul_assoc, ← add_mul, add_comm, hlz,
        one_mul]
    refine Ideal.mem_span_singleton'.mpr ⟨(↑g⁻¹ : R) * c, ?_⟩
    rw [mul_assoc, ← this, ← mul_assoc, Units.inv_mul, one_mul]
  rcases hL with htop | hmx
  · have hp0 : p = 0 := eq_zero_of_one_mem_topKer (htop ▸ Submodule.mem_top)
    left
    have : N ⊔ N' = ⊥ := by rw [hp, hp0, Ideal.span_singleton_eq_bot]
    exact le_trans le_sup_left (this ▸ bot_le)
  · by_cases hu' : u ∈ topKer p
    · by_cases hv' : v ∈ topKer p
      · exfalso
        refine hmx.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
        have := add_mem hrel
          (add_mem ((topKer p).mul_mem_left x hu') ((topKer p).mul_mem_left y hv'))
        simpa using this
      · left
        have hpb : p ∈ N' := by
          have := key v hv' hmx
          rw [hv] at this
          exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbN')) this
        exact le_trans le_sup_left (hp ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpb)))
    · right
      have hpa : p ∈ N := by
        have := key u hu' hmx
        rw [hu] at this
        exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haN)) this
      exact le_trans le_sup_right (hp ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpa)))

/-- **Submodules of `Re` form a chain** when `e` has a simple top (left Bezout, `R/J` of finite
length): two incomparable submodules would contain incomparable cyclic ones. -/
theorem chain_of_le_span {e : R} (he : IsIdempotentElem e) (hmax : (topKernel R e).IsMaximal)
    (N N' : Ideal R) (hN : N ≤ Ideal.span {e}) (hN' : N' ≤ Ideal.span {e}) :
    N ≤ N' ∨ N' ≤ N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, haN, haN'⟩, ⟨b, hbN', hbN⟩⟩ :=
    And.intro (IsConcreteLE.not_le_iff_exists.mp hcon.1) (IsConcreteLE.not_le_iff_exists.mp hcon.2)
  rcases chain_span hfin he hmax (hN haN) (hN' hbN') with h | h
  · exact haN' (h.trans ((Ideal.span_singleton_le_iff_mem _).mpr hbN')
      (Ideal.mem_span_singleton_self a))
  · exact hbN (h.trans ((Ideal.span_singleton_le_iff_mem _).mpr haN)
      (Ideal.mem_span_singleton_self b))

end BezoutSerial

end DartLean
