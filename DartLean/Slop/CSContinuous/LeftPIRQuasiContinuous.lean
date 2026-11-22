module

public import DartLean.Slop.Divisibility.LeftPIRBezout
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_106.Meta
public import DartLean.Slop.Divisibility.LeftPIRCS

@[expose] public section

/-! # Left principal ideal rings that are right quasi-continuous are Ikeda–Nakayama

Engine of `T_101219` / `T_101220`.  By Johnson's decomposition a left PIR is a finite product of
primary left PIRs `B` (nilpotent `W`, `B ⧸ W` prime); right quasi-continuity passes to the factors
(`P_109_left_of_pi`) and Ikeda–Nakayama back to the product.

* **Non-prime factor** (`DartLean.LeftPIRCS.isArtinianRing_of_primary_of_cs`): a primary left PIR that is right CS and
  not prime is left Artinian, hence quasi-Frobenius (`PIRPrimaryQF.P_19_of_isCSRing_op`), hence
  Ikeda–Nakayama on both sides.
  - Right CS ∧ left Noetherian ⟹ finite right uniform dimension (`P_85_right_of_isCSRing_op`): CS
    closures `e_n B` of the tails `⊕_{k ≥ n} f k`, and ACC on the left annihilators of the tails.
  - `W² ≠ 0`: `T_101137` (`PIRPrimaryOre.isArtinianRing_of_sq_ne_bot`).
  - `W² = 0`, `W = B w`: if `c̄` is regular then `c B` is essential (its CS closure `g B` has
    `ḡ = 1`), and no `0 ≠ k ∈ W` has `c k = 0` (`not_regular_of_cs`: the right ideals
    `{p ∈ W | cⁿ p = 0}` would grow forever, `W` being nonsingular over `B ⧸ W`).  So `ℓ(w) ⊆ W`
    (rank trick), and Steps 2–4 of `T_101137` (with `k = 1`) make `B ⧸ W` semisimple.
* **Prime factor** (`P_106_of_prime`): a prime left PIR that is right quasi-continuous is a domain
  (no nontrivial idempotents: right uniform, right nonsingular) or semisimple.  With a nontrivial
  idempotent `e`, every idempotent `f = ε + x` (`x ∈ (1 - ε) Q ε`, `ε = e`) of the two-sided
  classical quotient ring `Q` lies in `B`: `B ∩ f Q` and `B ∩ (1 - f) Q` are closed, hence summands,
  independent and with essential sum, hence `B = (B ∩ f Q) ⊕ (B ∩ (1 - f) Q)` by quasi-continuity
  (S. H. Mohamed, B. J. Müller, *Continuous and Discrete Modules*, LMS LN 147, Thm 2.8).  So the
  off-diagonal corners of `Q` lie in `B`, and since `Q` is simple so do the diagonal ones: `B = Q`.
  A domain that is left and right uniform is Ikeda–Nakayama on both sides.
-/

universe u

namespace DartLean.LeftPIRQC

open _root_.Ideal MulOpposite PIRPrimaryOre

/-! ### Transfer along products -/

section Pi

variable {ι : Type*} {C : ι → Type u} [∀ i, Ring (C i)]

/-- **Quasi-continuity passes to a factor of a product.** -/
theorem P_109_left_of_pi (h : P_109.left (∀ j, C j)) (i : ι) : P_109.left (C i) := by
  classical
  refine ⟨PIRPrimaryQF.isCSRing_of_pi h.1 i, fun e f he hf hef => ?_⟩
  let E : ∀ j, C j := Pi.single i e
  let F : ∀ j, C j := Pi.single i f
  have hE : IsIdempotentElem E := by
    change Pi.single i e * Pi.single i e = Pi.single i e
    rw [← Pi.single_mul, he.eq]
  have hF : IsIdempotentElem F := by
    change Pi.single i f * Pi.single i f = Pi.single i f
    rw [← Pi.single_mul, hf.eq]
  have hsingle : ∀ (a : ∀ j, C j) (x : C i), a * Pi.single i x = Pi.single i (a i * x) := by
    intro a x
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  have hEF : span {E} ⊓ span {F} = (⊥ : Ideal (∀ j, C j)) := by
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨a, rfl⟩ := mem_span_singleton'.mp hx.1
    obtain ⟨b, hb⟩ := mem_span_singleton'.mp hx.2
    have hai : a i * e ∈ span {e} ⊓ span {f} :=
      ⟨mem_span_singleton'.mpr ⟨_, rfl⟩, mem_span_singleton'.mpr ⟨b i, by
        have := congrFun hb i
        simpa [F, E, hsingle] using this⟩⟩
    rw [hef] at hai
    have h0 : a i * e = 0 := hai
    change a * E = 0
    rw [show E = Pi.single i e from rfl, hsingle, h0, Pi.single_zero]
  obtain ⟨p, hp⟩ := h.2 E F hE hF hEF
  have hmemEF : ∀ y : C i, y ∈ span {e} ⊔ span {f} →
      (Pi.single i y : ∀ j, C j) ∈ span {E} ⊔ span {F} := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a', rfl⟩ := mem_span_singleton'.mp ha
    obtain ⟨b', rfl⟩ := mem_span_singleton'.mp hb
    refine Submodule.mem_sup.mpr ⟨Pi.single i a' * E, mul_mem_left _ _ (mem_span_singleton_self _),
      Pi.single i b' * F, mul_mem_left _ _ (mem_span_singleton_self _), ?_⟩
    rw [show E = Pi.single i e from rfl, show F = Pi.single i f from rfl, hsingle, hsingle,
      ← Pi.single_add]
    simp
  refine ⟨PiIdeal.proj p i, ?_, ?_⟩
  · refine Submodule.disjoint_def.mpr fun y hy hyp => ?_
    have h1 := hmemEF y hy
    have h2 := (PIRPrimaryQF.mem_proj_iff_single p i y).mp hyp
    have := Submodule.disjoint_def.mp hp.disjoint _ h1 h2
    simpa using congrFun this i
  · refine codisjoint_iff.mpr (eq_top_iff.mpr fun y _ => ?_)
    have h1 : (Pi.single i y : ∀ j, C j) ∈ (span {E} ⊔ span {F}) ⊔ p := by
      rw [hp.sup_eq_top]; trivial
    obtain ⟨d, hd, d', hd', hdd⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
    obtain ⟨a', rfl⟩ := mem_span_singleton'.mp ha
    obtain ⟨b', rfl⟩ := mem_span_singleton'.mp hb
    have hy : y = (a' i * e + b' i * f) + d' i := by
      have := congrFun hdd i
      simp only [Pi.add_apply, Pi.mul_apply, Pi.single_eq_same, E, F] at this
      exact this.symm
    rw [hy]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup (mul_mem_left _ _
      (mem_span_singleton_self _)) (mul_mem_left _ _ (mem_span_singleton_self _))) ?_
    refine (PIRPrimaryQF.mem_proj_iff_single p i _).mpr ?_
    have : (Pi.single i (d' i) : ∀ j, C j) = Pi.single i 1 * d' := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [this]
    exact mul_mem_left _ _ hd'

end Pi

/-! ### Right CS ∧ left Noetherian ⟹ finite right uniform dimension -/

section Udim

variable {B : Type u} [Ring B]

/-- **Right CS ∧ left Noetherian ⟹ finite right uniform dimension.** -/
theorem P_85_right_of_isCSRing_op [IsNoetherianRing B] (hcs : IsCSRing Bᵐᵒᵖ) : P_85.right B := by
  rintro ⟨f, hf0, hind⟩
  let T : ℕ → Ideal Bᵐᵒᵖ := fun n => ⨆ (k : ℕ) (_ : n ≤ k), f k
  have hfT : ∀ n, f n ≤ T n := fun n => le_iSup₂ (f := fun (k : ℕ) (_ : n ≤ k) => f k) n le_rfl
  have hTanti : ∀ n, T (n + 1) ≤ T n := fun n =>
    iSup₂_le fun k hk => le_iSup₂ (f := fun (k : ℕ) (_ : n ≤ k) => f k) k (by omega)
  -- left annihilators (in `B`) of the tails
  let L : ℕ → Ideal B := fun n =>
    { carrier := {x | ∀ y ∈ T n, x * y.unop = 0}
      add_mem' := fun ha hb y hy => by rw [add_mul, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => zero_mul _
      smul_mem' := fun r x hx y hy => by
        change r * x * y.unop = 0
        rw [mul_assoc, hx y hy, mul_zero] }
  have hLmono : Monotone L := by
    refine monotone_nat_of_le_succ fun n x hx y hy => hx y (hTanti n hy)
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition (⟨L, hLmono⟩ : ℕ →o Ideal B)
  have hLN : L (N + 1) ≤ L N := le_of_eq (hN (N + 1) (Nat.le_succ N)).symm
  obtain ⟨D, ⟨D', hDD'⟩, hTD, hess⟩ := hcs (T (N + 1))
  obtain ⟨g, hgD, hDg⟩ := GoldieCS.exists_idem_of_isCompl hDD'
  -- `1 - g` kills `T (N + 1)`, hence `T N`
  have h1g : (1 - g.unop) ∈ L (N + 1) := by
    intro y hy
    have := congrArg unop ((hDg y).mp (hTD hy))
    simp only [unop_mul] at this
    rw [sub_mul, one_mul, this, sub_self]
  have hfD : f N ≤ D := by
    intro y hy
    refine (hDg y).mpr (unop_injective ?_)
    have := hLN h1g y (hfT N hy)
    rw [sub_mul, one_mul, sub_eq_zero] at this
    simpa using this.symm
  have hne := hess (f N) hfD (hf0 N)
  apply hne
  refine eq_bot_iff.mpr fun y hy => ?_
  refine (Submodule.disjoint_def.mp (hind N)) y hy.2 ?_
  refine (iSup₂_le fun k hk => ?_ : T (N + 1) ≤ ⨆ (k : ℕ) (_ : k ≠ N), f k) hy.1
  exact le_iSup₂ (f := fun (k : ℕ) (_ : k ≠ N) => f k) k (by omega)

end Udim

/-! ### The non-prime primary case -/

section NonPrime

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B] (W : Ideal B) [W.IsTwoSided]

omit [IsPrincipalIdealRing B] in
/-- **Regular residues give essential right ideals** in a right CS ring with nilpotent `W`: the CS
closure `g B` of `c B` has `ḡ = 1`, so `g = 1`. -/
theorem exists_mul_eq_of_regular (hcs : IsCSRing Bᵐᵒᵖ) {t : ℕ} (ht : W ^ t = ⊥) {c : B}
    (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (B ⧸ W)) {y : B} (hy : y ≠ 0) :
    ∃ b b', y * b = c * b' ∧ y * b ≠ 0 := by
  obtain ⟨D, ⟨D', hDD'⟩, hND, hess⟩ := hcs (span {op c})
  obtain ⟨g, hgD, hDg⟩ := GoldieCS.exists_idem_of_isCompl hDD'
  have hgc : g.unop * c = c := by
    simpa using congrArg unop ((hDg _).mp (hND (mem_span_singleton_self _)))
  have hgg : g.unop * g.unop = g.unop := by simpa using congrArg unop ((hDg g).mp hgD)
  have h1 : 1 - g.unop ∈ W := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine (mem_nonZeroDivisors_iff.mp hc).2 _ ?_
    rw [← map_mul, sub_mul, one_mul, hgc, sub_self, map_zero]
  have hidem : IsIdempotentElem (1 - g.unop) := by
    change (1 - g.unop) * (1 - g.unop) = 1 - g.unop
    rw [sub_mul, one_mul, mul_sub, mul_one, hgg, sub_self, sub_zero]
  have hnil : IsNilpotent (1 - g.unop) := ⟨t, by
    have := Ideal.pow_mem_pow h1 t
    rwa [ht, Submodule.mem_bot] at this⟩
  have hg1 : g = 1 := by
    have := hidem.eq_zero_of_isNilpotent hnil
    rw [sub_eq_zero] at this
    exact unop_injective this.symm
  have hDtop : ∀ x, x ∈ D := fun x => (hDg x).mpr (by rw [hg1, mul_one])
  have hy' : span {op y} ≠ (⊥ : Ideal Bᵐᵒᵖ) := by
    rw [Ne, span_singleton_eq_bot]
    exact fun h => hy (op_injective h)
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hess _ (fun x _ => hDtop x) hy')
  obtain ⟨a, rfl⟩ := mem_span_singleton'.mp hx1
  obtain ⟨a', ha'⟩ := mem_span_singleton'.mp hx2
  refine ⟨a'.unop, a.unop, by simpa using congrArg unop ha', fun h => hx0 ?_⟩
  rw [← ha']
  exact unop_injective (by simpa using h)

variable (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) (hW2 : W ^ 2 = ⊥)
  (hW0 : W ≠ ⊥) (h85 : P_85.right B)
include hprime hW2 hW0 h85

/-- **`W` is nonsingular over `B ⧸ W`** (`W² = 0`): for `0 ≠ k ∈ W` some `k f ≠ 0` has
`{x | k f x = 0} ⊆ {x | f x ∈ W}`.  Otherwise `{b̄ | k b = 0}` would be an essential right ideal of
the right Goldie ring `B ⧸ W`, containing a regular `d̄`; but right multiplication by `d` is
injective on `W` (it is onto, and `W` is a Noetherian left module). -/
theorem exists_mul_ne_zero {k : B} (hk : k ∈ W) (hk0 : k ≠ 0) :
    ∃ f, k * f ≠ 0 ∧ ∀ x, k * f * x = 0 → f * x ∈ W := by
  by_contra hcon
  push Not at hcon
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := prime_quotient W hprime
  set π := Ideal.Quotient.mk W with hπ
  have hkW : ∀ x ∈ W, k * x = 0 := fun x hx => mul_eq_zero_of_sq_eq_bot W hW2 hk hx
  -- the right ideal `{b̄ | k b = 0}` of `B ⧸ W`, in `(B ⧸ W)ᵐᵒᵖ`
  let E0 : Ideal Bᵐᵒᵖ :=
    { carrier := {y | k * y.unop = 0}
      add_mem' := fun {a b} ha hb => by
        change k * (a.unop + b.unop) = 0
        rw [mul_add, ha, hb, add_zero]
      zero_mem' := by change k * (0 : B) = 0; rw [mul_zero]
      smul_mem' := fun r x hx => by
        change k * (x.unop * r.unop) = 0
        change k * x.unop = 0 at hx
        rw [← mul_assoc, hx, zero_mul] }
  have hπop : Function.Surjective (RingHom.op π) := fun y => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨op x, by simp [π, hx]⟩
  let E : Ideal (B ⧸ W)ᵐᵒᵖ := E0.map (RingHom.op π)
  have hmemE : ∀ b : B, op (π b) ∈ E ↔ k * b = 0 := by
    intro b
    constructor
    · intro h
      obtain ⟨y, hy, hyb⟩ := (Ideal.mem_map_iff_of_surjective _ hπop).mp h
      have h0 : y.unop - b ∈ W := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        simpa [π] using congrArg unop hyb
      have := hkW _ h0
      change k * y.unop = 0 at hy
      rw [mul_sub, hy, zero_sub, neg_eq_zero] at this
      exact this
    · intro h
      exact Ideal.mem_map_of_mem (RingHom.op π) (show op b ∈ E0 from h)
  have hess : IsEssential E := by
    intro K hK
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.unop
    have hxf : x = op (π f) := by rw [hf]; rfl
    have hfW : f ∉ W := fun h => hx0 (by
      rw [hxf, (Ideal.Quotient.eq_zero_iff_mem).mpr h, op_zero])
    by_cases hkf : k * f = 0
    · intro hbot
      have : x ∈ E ⊓ K := ⟨hxf ▸ (hmemE f).mpr hkf, hxK⟩
      rw [hbot] at this
      exact hx0 this
    · obtain ⟨b, hb0, hbW⟩ := hcon f hkf
      intro hbot
      have hmem : op (π (f * b)) ∈ E ⊓ K := by
        refine ⟨(hmemE _).mpr (by rw [← mul_assoc, hb0]), ?_⟩
        rw [map_mul, op_mul, ← hxf]
        exact K.smul_mem _ hxK
      rw [hbot, Submodule.mem_bot, op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at hmem
      exact hbW hmem
  have h85A : P_85.right (B ⧸ W) := P_85_right_quotient W hprime hW2 hW0 h85
  obtain ⟨d', hd'E, hd'reg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential (R := (B ⧸ W)ᵐᵒᵖ)
    ((P_11.symmetric_iff (B ⧸ W)).mp (Goldie.semiprime_of_prime hprimeA))
    (isLeftNonsingular_op hprimeA) h85A hess
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective d'.unop
  have hdd : d' = op (π d) := by rw [hd]; rfl
  have hkd : k * d = 0 := (hmemE d).mp (hdd ▸ hd'E)
  have hdreg : π d ∈ nonZeroDivisors (B ⧸ W) := by
    have := PIROre.unop_mem_nonZeroDivisors' hd'reg
    rwa [hdd] at this
  -- right multiplication by `d` is injective on `W`
  let φ : W →ₗ[B] W := (LinearMap.mulRight B d).restrict fun x hx => W.mul_mem_right d hx
  have hsurj : Function.Surjective φ := by
    rintro ⟨p, hp⟩
    obtain ⟨q, hq, rfl⟩ := exists_eq_mul_of_mem W hW2 hdreg hp
    exact ⟨⟨q, hq⟩, rfl⟩
  have hinj := IsNoetherian.injective_of_surjective_endomorphism φ hsurj
  have : φ ⟨k, hk⟩ = φ 0 := by
    rw [map_zero]
    exact Subtype.ext hkd
  exact hk0 (congrArg Subtype.val (hinj this))

/-- **No `0 ≠ k ∈ W` is killed by an element with regular residue** (right CS, `W² = 0`). -/
theorem not_regular_of_cs (hcs : IsCSRing Bᵐᵒᵖ) {z : B}
    (hreg : Ideal.Quotient.mk W z ∈ nonZeroDivisors (B ⧸ W)) {k₀ : B} (hk₀ : k₀ ∈ W)
    (hk₀0 : k₀ ≠ 0) (hz : z * k₀ = 0) : False := by
  have hpre : ∀ n : ℕ, ∃ p ∈ W, ∃ f, z ^ n * p * f ≠ 0 ∧ z * (z ^ n * p) = 0 ∧
      ∀ x, z ^ n * p * f * x = 0 → f * x ∈ W := by
    intro n
    have hregn : Ideal.Quotient.mk W (z ^ n) ∈ nonZeroDivisors (B ⧸ W) := by
      rw [map_pow]; exact pow_mem hreg n
    obtain ⟨b, b', hbb', hb0⟩ := exists_mul_eq_of_regular W hcs hW2 hregn hk₀0
    have hb'W : b' ∈ W := LeftPIRBezout.mem_of_mul_mem W hregn (hbb' ▸ W.mul_mem_right b hk₀)
    obtain ⟨f, hf0, hf⟩ := exists_mul_ne_zero W hprime hW2 hW0 h85
      (hbb' ▸ W.mul_mem_right b hk₀) (hbb' ▸ hb0)
    refine ⟨b', hb'W, f, hf0, ?_, hf⟩
    rw [← hbb', ← mul_assoc, hz, zero_mul]
  choose p hpW f hf0 hzp hf using hpre
  let A : ℕ → Submodule Bᵐᵒᵖ Bᵐᵒᵖ := fun n =>
    { carrier := {y | y.unop ∈ W ∧ z ^ n * y.unop = 0}
      add_mem' := fun {a b} ha hb => ⟨by simpa using W.add_mem ha.1 hb.1, by
        simp only [unop_add, mul_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun r y hy => ⟨by
        change y.unop * r.unop ∈ W
        exact W.mul_mem_right _ hy.1, by
        change z ^ n * (y.unop * r.unop) = 0
        rw [← mul_assoc, hy.2, zero_mul]⟩ }
  let C : ℕ → Submodule Bᵐᵒᵖ Bᵐᵒᵖ := fun n => Submodule.span Bᵐᵒᵖ {op (p n * f n)}
  have hmemC : ∀ n y, y ∈ C n → ∃ x : B, y.unop = p n * f n * x := by
    intro n y hy
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨x.unop, by simp⟩
  have hCA : ∀ n, C n ≤ A (n + 1) := by
    intro n
    rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨W.mul_mem_right _ (hpW n), ?_⟩
    rw [unop_op, pow_succ', mul_assoc, ← mul_assoc (z ^ n), ← mul_assoc, hzp n, zero_mul]
  have hAmono : Monotone A := by
    refine monotone_nat_of_le_succ fun n y hy => ⟨hy.1, ?_⟩
    rw [pow_succ', mul_assoc, hy.2, mul_zero]
  have hdisj : ∀ n, Disjoint (A n) (C n) := by
    intro n
    refine Submodule.disjoint_def.mpr fun y hyA hyC => ?_
    obtain ⟨x, hx⟩ := hmemC n y hyC
    have h0 : z ^ n * p n * f n * x = 0 := by
      have := hyA.2
      rw [hx] at this
      simpa only [mul_assoc] using this
    have hfx := hf n x h0
    have : y.unop = 0 := by
      rw [hx, mul_assoc]
      exact mul_eq_zero_of_sq_eq_bot W hW2 (hpW n) hfx
    simpa using congrArg op this
  have hC0 : ∀ n, C n ≠ ⊥ := by
    intro n h
    have : op (p n * f n) = 0 := by
      rw [← Submodule.mem_bot Bᵐᵒᵖ, ← h]; exact Submodule.mem_span_singleton_self _
    apply hf0 n
    rw [mul_assoc, show p n * f n = 0 by simpa using congrArg unop this, mul_zero]
  have hsup : ∀ n, (Finset.range n).sup C ≤ A n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.range_add_one, Finset.sup_insert]
        exact sup_le (hCA n) (ih.trans (hAmono (Nat.le_succ n)))
  exact h85 ⟨C, hC0, iSupIndep_nat_of_disjoint_sup_range C fun n =>
    ((hdisj n).symm.mono_right (hsup n))⟩

/-- **Square-zero case**: a primary left PIR with `W² = 0 ≠ W`, right CS and of finite right
uniform dimension is left Artinian. -/
theorem isArtinianRing_of_cs_of_sq_eq_bot (hcs : IsCSRing Bᵐᵒᵖ) : IsArtinianRing B := by
  obtain ⟨w, hw⟩ : ∃ w, W = span {w} := (IsPrincipalIdealRing.principal W).principal
  have : IsPrincipalIdealRing (B ⧸ W) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
  have hprimeA := prime_quotient W hprime
  have hwW : w ∈ W := hw ▸ mem_span_singleton_self w
  have hw0 : w ≠ 0 := fun h => hW0 (by rw [hw, h, span_singleton_eq_bot])
  have hk : W ^ (1 + 1) = ⊥ := hW2
  have hℓ : ∀ z, z * w = 0 → z ∈ W := fun z hz =>
    mem_of_mul_eq_zero_of_forall_notMem W hprime hw hk
      (fun z' hz' hreg => not_regular_of_cs W hprime hW2 hW0 h85 hcs hreg hwW hw0 hz') hz
  have hwk : w ^ 1 ≠ 0 := by rwa [pow_one]
  obtain ⟨ρ, hρ, hρinj, hρunit⟩ := exists_rho W hprime hw hk hwk le_rfl hℓ
  have hS3 : ∀ y, w ^ (1 - 1) * y * w = 0 → y ∈ W := fun y hy => hℓ y (by simpa using hy)
  have hss : IsSemisimpleRing (B ⧸ W) :=
    Goldie.isSemisimpleRing_of_forall_isUnit (Goldie.semiprime_of_prime hprimeA)
      (isLeftNonsingular_of_prime hprimeA) hasFiniteUniformDimension_of_isNoetherian
      fun c hc => isUnit_of_mem_nonZeroDivisors W hprime hw hk hwk le_rfl h85 ρ hρ hρinj
        hρunit hS3 hc
  exact PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient W hW2 hss

end NonPrime

section NonPrime'

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B]

omit [IsPrincipalIdealRing B] in
/-- A quasi-Frobenius ring is Ikeda–Nakayama on both sides (self-injective on both sides). -/
theorem P_106_of_P_19 (h : P_19 B) : P_106.left B ∧ P_106.right B :=
  ⟨P_106_left_of_injective h.2, P_106_left_of_injective (T_78_mirror.mp h).2⟩

end NonPrime'

/-! ### The prime case -/

section Uniform

variable {R : Type u} [Ring R]

/-- A domain whose nonzero left ideals pairwise meet is left Ikeda–Nakayama. -/
theorem P_106_left_of_uniform [NoZeroDivisors R]
    (h : ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥) : P_106.left R := by
  intro I J a
  constructor
  · intro ha
    by_cases hI : I = ⊥
    · refine ⟨a, 0, fun x hx => ?_, fun x _ => mul_zero x, (add_zero a).symm⟩
      rw [hI] at hx
      rw [(Submodule.mem_bot R).mp hx, zero_mul]
    by_cases hJ : J = ⊥
    · refine ⟨0, a, fun x _ => mul_zero x, fun x hx => ?_, (zero_add a).symm⟩
      rw [hJ] at hx
      rw [(Submodule.mem_bot R).mp hx, zero_mul]
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h I J hI hJ)
    have ha0 : a = 0 := (mul_eq_zero.mp (ha x hx)).resolve_left hx0
    exact ⟨0, 0, fun _ _ => mul_zero _, fun _ _ => mul_zero _, by rw [ha0, add_zero]⟩
  · rintro ⟨b, c, hb, hc, rfl⟩ x hx
    rw [mul_add, hb x hx.1, hc x hx.2, add_zero]

theorem P_106_left_of_subsingleton [Subsingleton R] : P_106.left R := fun _ _ _ =>
  ⟨fun _ => ⟨0, 0, fun _ _ => mul_zero _, fun _ _ => mul_zero _, Subsingleton.elim _ _⟩,
    fun _ _ _ => Subsingleton.elim _ _⟩

end Uniform

section Prime

open OreLocalization

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B]

/-- **A prime left PIR that is right quasi-continuous and has a nontrivial idempotent is
semisimple** (Mohamed–Müller 2.8 in the classical quotient ring). -/
theorem isSemisimpleRing_of_qc [Nontrivial B]
    (hprime : ∀ x y : B, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0) (hqc : P_109.right B)
    {e : B} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) : IsSemisimpleRing B := by
  have hsemi : ∀ a : B, (∀ r, a * r * a = 0) → a = 0 := Goldie.semiprime_of_prime hprime
  let := GoldieQuotient.oreSet hsemi
  have hcs : IsCSRing Bᵐᵒᵖ := hqc.1
  have h11 : P_11 B := hsemi
  have h86 : P_86.left B := ⟨hasFiniteUniformDimension_of_isNoetherian, inferInstance⟩
  have h86r : P_86.right B := GoldieCS.P_86_right_of_goldie_of_cs h11 h86 (P_110_of_isCSRing hcs)
  obtain ⟨instop⟩ : P_94.left Bᵐᵒᵖ := T_254 ⟨h86r, (P_11.symmetric_iff B).mp h11⟩
  have hns : IsLeftNonsingular Bᵐᵒᵖ := isLeftNonsingular_op hprime
  have hsimple : IsSimpleRing (OreLocalization (nonZeroDivisors B) B) :=
    GoldieQuotient.isSimpleRing hprime
  let ι := GoldieQuotient.ι (B := B)
  have hιinj : Function.Injective ι := GoldieQuotient.ι_injective
  have hunit : ∀ t ∈ nonZeroDivisors B, IsUnit (ι t) := fun t ht =>
    GoldieQuotient.isUnit_ι ⟨t, ht⟩
  have hfrac : ∀ q : OreLocalization (nonZeroDivisors B) B,
      ∃ t ∈ nonZeroDivisors B, ∃ b : B, q * ι t = ι b := by
    intro q
    obtain ⟨a, s, h⟩ := GoldieQuotient.exists_mul_eq q
    obtain ⟨s', hs', r', hore⟩ := OreGoldie.exists_ore (R := Bᵐᵒᵖ) (op a)
      ⟨op (s : B), OreGoldie.op_mem_nonZeroDivisors s.property⟩
    have hore' : a * s'.unop = (s : B) * r'.unop := by
      simpa using congrArg unop hore
    refine ⟨s'.unop, OreGoldie.unop_mem_nonZeroDivisors hs', r'.unop, ?_⟩
    apply (GoldieQuotient.isUnit_ι s).mul_right_injective
    change ι (s : B) * (q * ι s'.unop) = ι (s : B) * ι r'.unop
    rw [← mul_assoc, h, ← map_mul, hore', map_mul]
  -- `{y | f y = y}` is a summand `g B` for every idempotent `f` of `Q`
  have hsum : ∀ f : OreLocalization (nonZeroDivisors B) B, IsIdempotentElem f →
      ∃ g : Bᵐᵒᵖ, IsIdempotentElem g ∧ ∀ y : B, f * ι y = ι y ↔ op y ∈ span {g} := by
    intro f hf
    let A : Ideal Bᵐᵒᵖ :=
      { carrier := {y | f * ι y.unop = ι y.unop}
        add_mem' := fun {a b} ha hb => by
          change f * ι (a.unop + b.unop) = ι (a.unop + b.unop)
          rw [map_add, mul_add]
          change f * ι a.unop = ι a.unop at ha
          change f * ι b.unop = ι b.unop at hb
          rw [ha, hb]
        zero_mem' := by
          change f * ι (0 : B) = ι 0
          rw [map_zero, mul_zero]
        smul_mem' := fun r y hy => by
          change f * ι (y.unop * r.unop) = ι (y.unop * r.unop)
          change f * ι y.unop = ι y.unop at hy
          rw [map_mul, ← mul_assoc, hy] }
    have hA : ∀ y : Bᵐᵒᵖ, y ∈ A ↔ f * ι y.unop = ι y.unop := fun _ => Iff.rfl
    obtain ⟨D, ⟨D', hDD'⟩, hAD, hess⟩ := hcs A
    obtain ⟨g, hgD, hDg⟩ := GoldieCS.exists_idem_of_isCompl hDD'
    -- `A` is closed: `D ≤ A`
    have hDA : D ≤ A := by
      intro y hy
      set y' := y.unop
      obtain ⟨t, ht, b, hb⟩ := hfrac ((1 - f) * ι y')
      have hb0 : b = 0 := by
        refine op_injective (hns (op b) fun K hK => ?_)
        obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
        have hk0' : k.unop ≠ 0 := fun h => hk0 (unop_injective h)
        have hbk : ∀ m : B, f * ι (y' * t * m) = ι (y' * t * m) → b * m = 0 := by
          intro m hm
          apply hιinj
          rw [map_zero]
          calc ι (b * m) = (1 - f) * ι (y' * t * m) := by
                rw [map_mul, ← hb, map_mul, map_mul]; simp only [mul_assoc]
            _ = 0 := by rw [sub_mul, one_mul, hm, sub_self]
        have hmemK : ∀ m : B, op (k.unop * m) ∈ K := fun m => by
          rw [op_mul, op_unop]
          exact K.smul_mem _ hkK
        have hann : ∀ m : B, b * m = 0 → op m ∈ leftAnnihilator ({op b} : Set Bᵐᵒᵖ) := by
          intro m hm
          rw [mem_leftAnnihilator_singleton]
          exact unop_injective (by simpa using hm)
        by_cases hytk : y' * t * k.unop = 0
        · intro hbot
          have : k ∈ leftAnnihilator ({op b} : Set Bᵐᵒᵖ) ⊓ K := by
            refine ⟨?_, hkK⟩
            have := hann k.unop (hbk k.unop (by rw [hytk, map_zero, mul_zero]))
            simpa using this
          rw [hbot] at this
          exact hk0 this
        · have hD' : op (y' * t * k.unop) ∈ D := by
            have : op (y' * t * k.unop) = op (t * k.unop) * y := by simp [y', mul_assoc]
            rw [this]
            exact D.smul_mem _ hy
          have hspan : span {op (y' * t * k.unop)} ≤ D := (span_singleton_le_iff_mem _).mpr hD'
          have hspan0 : span {op (y' * t * k.unop)} ≠ (⊥ : Ideal Bᵐᵒᵖ) := by
            rw [Ne, span_singleton_eq_bot]
            exact fun h => hytk (op_injective h)
          obtain ⟨z, ⟨hzA, hzs⟩, hz0⟩ :=
            Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hspan hspan0)
          obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hzs
          have hzu : (c * op (y' * t * k.unop)).unop = y' * t * (k.unop * c.unop) := by
            simp [mul_assoc]
          intro hbot
          have hmem : op (k.unop * c.unop) ∈ leftAnnihilator ({op b} : Set Bᵐᵒᵖ) ⊓ K := by
            refine ⟨hann _ (hbk _ ?_), hmemK _⟩
            rw [← hzu]
            exact (hA _).mp hzA
          rw [hbot, Submodule.mem_bot] at hmem
          apply hz0
          apply unop_injective
          rw [hzu, show k.unop * c.unop = 0 by simpa using congrArg unop hmem, mul_zero]
          rfl
      rw [hb0, map_zero] at hb
      have h0 : (1 - f) * ι y' = 0 := (hunit t ht).mul_left_eq_zero.mp hb
      rw [sub_mul, one_mul, sub_eq_zero] at h0
      exact (hA y).mpr h0.symm
    have hAD' : A = D := le_antisymm hAD hDA
    have hgg : g * g = g := (hDg g).mp hgD
    refine ⟨g, hgg, fun y => ?_⟩
    rw [show (f * ι y = ι y) ↔ op y ∈ A from Iff.rfl, hAD']
    constructor
    · intro h
      rw [← (hDg _).mp h]
      exact mul_mem_left _ _ (mem_span_singleton_self g)
    · intro h
      obtain ⟨c, hc⟩ := mem_span_singleton'.mp h
      rw [← hc]
      exact D.mul_mem_left c hgD
  -- **Mohamed–Müller 2.8**: `x ∈ (1 - ε) Q ε` lies in `B`
  have hoff : ∀ e' : B, IsIdempotentElem e' → ∀ x : OreLocalization (nonZeroDivisors B) B,
      x = (1 - ι e') * x * ι e' → x ∈ ι.range := by
    intro e' he' x hx
    set ε := ι e' with hε
    have hεε : ε * ε = ε := by rw [hε, ← map_mul, he'.eq]
    have hεx : ε * x = 0 := by
      rw [hx, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hεε, sub_self, zero_mul, zero_mul]
    have hxε : x * ε = x := by rw [hx, mul_assoc, hεε]
    have hxx : x * x = 0 := by
      rw [show x * x = x * ε * x by rw [hxε], mul_assoc, hεx, mul_zero]
    set f := ε + x with hf
    have hfidem : IsIdempotentElem f := by
      change (ε + x) * (ε + x) = ε + x
      rw [add_mul, mul_add, mul_add, hεε, hεx, hxε, hxx, add_zero, add_zero]
    obtain ⟨g₁, hg₁, hA₁⟩ := hsum f hfidem
    obtain ⟨g₂, hg₂, hA₂⟩ := hsum (1 - f) hfidem.one_sub
    have hdisj : span {g₁} ⊓ span {g₂} = (⊥ : Ideal Bᵐᵒᵖ) := by
      refine eq_bot_iff.mpr fun y hy => ?_
      have h1 := (hA₁ y.unop).mpr (by simpa using hy.1)
      have h2 := (hA₂ y.unop).mpr (by simpa using hy.2)
      rw [sub_mul, one_mul, h1, sub_self] at h2
      have : y.unop = 0 := hιinj (by rw [← h2, map_zero])
      exact (Submodule.mem_bot _).mpr (unop_injective this)
    obtain ⟨p, hp⟩ := hqc.2 g₁ g₂ hg₁ hg₂ hdisj
    have hp0 : p = ⊥ := by
      refine eq_bot_iff.mpr fun k hk => ?_
      set y := k.unop
      obtain ⟨t, ht, b, hb⟩ := hfrac (f * ι y)
      have hfb : f * ι b = ι b := by
        rw [← hb, ← mul_assoc, ← mul_assoc, hfidem.eq]
      have hbA : op b ∈ span {g₁} := (hA₁ b).mp hfb
      have hbA' : op (y * t - b) ∈ span {g₂} := by
        refine (hA₂ _).mp ?_
        rw [map_sub, map_mul]
        have : (1 - f) * (ι y * ι t - ι b) = ι y * ι t - ι b - (f * ι y * ι t - f * ι b) := by
          noncomm_ring
        rw [this, hb, hfb, sub_self, sub_zero]
      have hmem : op (y * t) ∈ span {g₁} ⊔ span {g₂} := by
        have : op (y * t) = op b + op (y * t - b) := by rw [← op_add, add_sub_cancel]
        rw [this]
        exact Submodule.add_mem_sup hbA hbA'
      have hmemp : op (y * t) ∈ p := by
        rw [op_mul, op_unop]
        exact p.smul_mem _ hk
      have h0 := Submodule.disjoint_def.mp hp.disjoint _ hmem hmemp
      have hyt : y * t = 0 := by simpa using congrArg unop h0
      have : y = 0 := (mem_nonZeroDivisors_iff.mp ht).2 y hyt
      exact (Submodule.mem_bot _).mpr (unop_injective this)
    have htop : span {g₁} ⊔ span {g₂} = (⊤ : Ideal Bᵐᵒᵖ) := by
      have := hp.sup_eq_top
      rwa [hp0, sup_bot_eq] at this
    have h1mem : (1 : Bᵐᵒᵖ) ∈ span {g₁} ⊔ span {g₂} := by rw [htop]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := Submodule.mem_sup.mp h1mem
    have hf1 := (hA₁ u₁.unop).mpr (by simpa using hu₁)
    have hf2 := (hA₂ u₂.unop).mpr (by simpa using hu₂)
    rw [sub_mul, one_mul, sub_eq_self] at hf2
    have h1 : u₁.unop + u₂.unop = 1 := by simpa using congrArg unop hu
    have hfr : f = ι u₁.unop := by
      rw [← mul_one f, ← map_one ι, ← h1, map_add, mul_add, hf1, hf2, add_zero]
    refine ⟨u₁.unop - e', ?_⟩
    rw [map_sub, ← hfr, hf, add_sub_cancel_left]
  -- the corners
  set ε := ι e with hε
  have hεε : ε * ε = ε := by rw [hε, ← map_mul, he.eq]
  have hε1 : (1 - ε) * (1 - ε) = 1 - ε := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hεε, sub_self, sub_zero]
  have hO₁ : ∀ q, ε * q * (1 - ε) ∈ ι.range := fun q => by
    refine hoff (1 - e) he.one_sub _ ?_
    rw [map_sub, map_one, ← hε, sub_sub_cancel]
    calc ε * q * (1 - ε) = (ε * ε) * q * ((1 - ε) * (1 - ε)) := by rw [hεε, hε1]
      _ = ε * (ε * q * (1 - ε)) * (1 - ε) := by simp only [mul_assoc]
  have hO₂ : ∀ q, (1 - ε) * q * ε ∈ ι.range := fun q => by
    refine hoff e he _ ?_
    rw [← hε]
    calc (1 - ε) * q * ε = ((1 - ε) * (1 - ε)) * q * (ε * ε) := by rw [hεε, hε1]
      _ = (1 - ε) * ((1 - ε) * q * ε) * ε := by simp only [mul_assoc]
  -- diagonal corners via simplicity of `Q`
  have hdiag : ∀ (u : OreLocalization (nonZeroDivisors B) B), u * u = u →
      (∀ a b, u * a * (1 - u) * b * u ∈ ι.range) → 1 - u ≠ 0 →
      ∀ q, u * q * u ∈ ι.range := by
    intro u _ hu hu0 q
    let I : TwoSidedIdeal (OreLocalization (nonZeroDivisors B) B) :=
      TwoSidedIdeal.mk' {x | ∀ a b, u * a * x * b * u ∈ ι.range}
        (fun a b => by simp)
        (fun {x y} hx hy a b => by
          rw [mul_add, add_mul, add_mul]
          exact add_mem (hx a b) (hy a b))
        (fun {x} hx a b => by
          rw [mul_neg, neg_mul, neg_mul]
          exact neg_mem (hx a b))
        (fun {x y} hy a b => by
          rw [show u * a * (x * y) * b * u = u * (a * x) * y * b * u by simp only [mul_assoc]]
          exact hy _ b)
        (fun {x y} hx a b => by
          rw [show u * a * (x * y) * b * u = u * a * x * (y * b) * u by simp only [mul_assoc]]
          exact hx a _)
    have hI : (1 - u) ∈ I := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr hu
    rcases eq_bot_or_eq_top I with h | h
    · exfalso
      apply hu0
      have : (1 - u) ∈ (⊥ : TwoSidedIdeal _) := h ▸ hI
      simpa using this
    · have h1 : (1 : OreLocalization (nonZeroDivisors B) B) ∈ I := by
        rw [h]; exact TwoSidedIdeal.mem_top _
      have := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h1 q 1
      simpa using this
  have hd₁ : ∀ q, ε * q * ε ∈ ι.range := by
    refine hdiag ε hεε (fun a b => ?_) ?_
    · rw [show ε * a * (1 - ε) * b * ε = (ε * a * (1 - ε)) * ((1 - ε) * b * ε) by
        rw [show ε * a * (1 - ε) * ((1 - ε) * b * ε) = ε * a * ((1 - ε) * (1 - ε)) * b * ε by
          simp only [mul_assoc], hε1]]
      exact mul_mem (hO₁ a) (hO₂ b)
    · intro h
      apply he1
      apply hιinj
      rw [map_one, ← hε, ← sub_eq_zero, ← neg_sub, h, neg_zero]
  have hd₂ : ∀ q, (1 - ε) * q * (1 - ε) ∈ ι.range := by
    refine hdiag (1 - ε) hε1 (fun a b => ?_) ?_
    · rw [sub_sub_cancel]
      rw [show (1 - ε) * a * ε * b * (1 - ε) = ((1 - ε) * a * ε) * (ε * b * (1 - ε)) by
        rw [show (1 - ε) * a * ε * (ε * b * (1 - ε)) = (1 - ε) * a * (ε * ε) * b * (1 - ε) by
          simp only [mul_assoc], hεε]]
      exact mul_mem (hO₂ a) (hO₁ b)
    · rw [sub_sub_cancel]
      intro h
      apply he0
      apply hιinj
      rw [map_zero, ← hε, h]
  have hall : ∀ q, q ∈ ι.range := by
    intro q
    have e : q = ε * q * ε + ε * q * (1 - ε) + (1 - ε) * q * ε + (1 - ε) * q * (1 - ε) := by
      noncomm_ring
    rw [e]
    exact add_mem (add_mem (add_mem (hd₁ q) (hO₁ q)) (hO₂ q)) (hd₂ q)
  have hunitB : ∀ s ∈ nonZeroDivisors B, IsUnit s := by
    intro s hs
    obtain ⟨u, hu⟩ := hunit s hs
    obtain ⟨c, hc⟩ := hall (↑u⁻¹ : OreLocalization (nonZeroDivisors B) B)
    have h1 : s * c = 1 := hιinj (by rw [map_mul, map_one, hc, ← hu, Units.mul_inv])
    have h2 : c * s = 1 := hιinj (by rw [map_mul, map_one, hc, ← hu, Units.inv_mul])
    exact ⟨⟨s, c, h1, h2⟩, rfl⟩
  exact Goldie.isSemisimpleRing_of_forall_isUnit hsemi (isLeftNonsingular_of_prime hprime)
    hasFiniteUniformDimension_of_isNoetherian hunitB

/-- **A prime left PIR that is right quasi-continuous is Ikeda–Nakayama on both sides**: it is
semisimple, or a domain that is left uniform (left Noetherian) and right uniform (right CS
without nontrivial idempotents). -/
theorem P_106_of_prime (hprime : ∀ x y : B, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0)
    (hqc : P_109.right B) : P_106.left B ∧ P_106.right B := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton Bᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    exact ⟨P_106_left_of_subsingleton, P_106_left_of_subsingleton (R := Bᵐᵒᵖ)⟩
  have hcs : IsCSRing Bᵐᵒᵖ := hqc.1
  have hns : IsLeftNonsingular Bᵐᵒᵖ := isLeftNonsingular_op hprime
  by_cases hidem : ∃ e : B, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1
  · obtain ⟨e, he, he0, he1⟩ := hidem
    have hss := isSemisimpleRing_of_qc hprime hqc he he0 he1
    have hss' : IsSemisimpleRing Bᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hss
    exact ⟨P_106_left_of_injective (Module.injective_of_isSemisimpleRing B B),
      P_106_left_of_injective (Module.injective_of_isSemisimpleRing Bᵐᵒᵖ Bᵐᵒᵖ)⟩
  push Not at hidem
  -- `B_B` is uniform
  have huni : ∀ I J : Ideal Bᵐᵒᵖ, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
    intro I J hI hJ
    obtain ⟨D, ⟨D', hDD'⟩, hID, hess⟩ := hcs I
    obtain ⟨g, hgD, hDg⟩ := GoldieCS.exists_idem_of_isCompl hDD'
    have hg : IsIdempotentElem g.unop := by
      change g.unop * g.unop = g.unop
      simpa using congrArg unop ((hDg g).mp hgD)
    have hg0 : g.unop ≠ 0 := by
      intro h0
      apply hI
      refine eq_bot_iff.mpr fun x hx => ?_
      have := (hDg x).mp (hID hx)
      rw [show g = 0 from unop_injective h0, mul_zero] at this
      exact (Submodule.mem_bot _).mpr this.symm
    have hg1 : g = 1 := unop_injective (hidem _ hg hg0)
    exact hess J (fun x _ => (hDg x).mpr (by rw [hg1, mul_one])) hJ
  have hdom : NoZeroDivisors B := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hc
    push Not at hc
    apply hc.1
    refine op_injective (hns (op x) fun K hK => huni _ K ?_ hK)
    intro hbot
    have hmem : op y ∈ leftAnnihilator ({op x} : Set Bᵐᵒᵖ) := by
      rw [mem_leftAnnihilator_singleton]
      exact unop_injective (by simpa using hxy)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hc.2 (op_injective hmem)
  -- `B` is left uniform (left Noetherian domain)
  have hsemi : ∀ a : B, (∀ r, a * r * a = 0) → a = 0 := Goldie.semiprime_of_prime hprime
  have hluni : ∀ I J : Ideal B, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
    intro I J hI hJ
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have hbreg : b ∈ nonZeroDivisors B := mem_nonZeroDivisors_of_ne_zero hb0
    obtain ⟨u, v, huv⟩ := Goldie.exists_ore hsemi inferInstance
      hasFiniteUniformDimension_of_isNoetherian a ⟨b, hbreg⟩
    intro hbot
    have hmem : (u : B) * a ∈ I ⊓ J := ⟨I.mul_mem_left _ haI, huv ▸ J.mul_mem_left _ hbJ⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact ha0 ((mul_eq_zero.mp hmem).resolve_left (nonZeroDivisors.coe_ne_zero u))
  exact ⟨P_106_left_of_uniform hluni, P_106_left_of_uniform (R := Bᵐᵒᵖ) huni⟩

end Prime

/-! ### Assembly -/

section Assembly

variable {B : Type u} [Ring B] [IsPrincipalIdealRing B]

/-- **A primary left PIR that is right quasi-continuous is Ikeda–Nakayama on both sides.** -/
theorem P_106_of_primary (W : Ideal B) [W.IsTwoSided] {t : ℕ} (ht : W ^ t = ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) (hqc : P_109.right B) :
    P_106.left B ∧ P_106.right B := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton Bᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    exact ⟨P_106_left_of_subsingleton, P_106_left_of_subsingleton (R := Bᵐᵒᵖ)⟩
  by_cases hW : W = ⊥
  · subst hW
    exact P_106_of_prime (fun x y h => by simpa using hprime x y (by simpa using h)) hqc
  have := DartLean.LeftPIRCS.isArtinianRing_of_primary_of_cs W ht hprime hW hqc.1
  exact P_106_of_P_19
    (PIRPrimaryQF.P_19_of_isCSRing_op (PIRPrimaryQF.setup_of_primary W ht hprime) hqc.1)

/-- **A left PIR that is right quasi-continuous is Ikeda–Nakayama on both sides**
(`T_101219`, `T_101220`). -/
theorem P_106_of_P_109_right {R : Type u} [Ring R] [IsPrincipalIdealRing R]
    (hqc : P_109.right R) : P_106.left R ∧ P_106.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton Rᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
    exact ⟨P_106_left_of_subsingleton, P_106_left_of_subsingleton (R := Rᵐᵒᵖ)⟩
  obtain ⟨ι, _, T, _, ⟨e⟩, hfac⟩ := PIRPrimaryOre.exists_ringEquiv_pi_primary (R := R)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton (∀ i, R ⧸ T i) := inferInstance
    exact one_ne_zero (e.injective (Subsingleton.elim _ _))
  let eop : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ := (RingEquiv.op e).trans (piMulOppositeRingEquiv _)
  have hqcpi : P_109.left (∀ i, (R ⧸ T i)ᵐᵒᵖ) := P_109.well_defined eop hqc
  have hfac' : ∀ i, P_106.left (R ⧸ T i) ∧ P_106.right (R ⧸ T i) := by
    intro i
    obtain ⟨W, _, t, ht, hprime⟩ := hfac i
    have : IsPrincipalIdealRing (R ⧸ T i) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
    exact P_106_of_primary W ht hprime (P_109_left_of_pi hqcpi i)
  refine ⟨P_106.well_defined e.symm (MP_6_P_106 _ fun i => (hfac' i).1), ?_⟩
  exact P_106.well_defined eop.symm (MP_6_P_106 _ fun i => (hfac' i).2)

end Assembly

end DartLean.LeftPIRQC
