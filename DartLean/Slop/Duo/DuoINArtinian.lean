module

public import DartLean.Slop.Duo.DuoINLayer

@[expose] public section

/-! # Local left duo right IN rings with T-nilpotent radical are Artinian

In the `DuoIN.Setting` (local, left duo, right IN, right Kasch element),
`U = J / J²` is finite-dimensional (`DuoIN.Setting.finite_U`), so (duo) `J = ∑ R uᵢ + J²` for
finitely many `uᵢ`.  If moreover `J` is left T-nilpotent in the sense of `P_82`
(`f₀ f₁ ⋯ fₙ = 0` eventually, `DuoIN.TNil`), then

* `DuoIN.mem_of_tnil` (Nakayama for the left module `J / F`): `J = ∑ R uᵢ`;
* `DuoIN.exists_words_eq_zero` (König's lemma on the monomials `u_{i₁} ⋯ u_{iₙ}`, which span
  `Jⁿ` by duo): `J` is nilpotent;
* `DuoIN.Setting.isArtinianRing`: `R` is semiprimary with finitely generated `J`, hence left
  Noetherian (`IsSemiprimaryRing.isNoetherianRing_iff_jacobson_fg`) and left Artinian
  (Hopkins–Levitzki).
-/

universe u

namespace DartLean

namespace DuoIN

open MulOpposite

variable {R : Type u} [Ring R]

variable (R) in
/-- The nonunits are left T-nilpotent, in the product order of `P_82`. -/
def TNil : Prop :=
  ∀ f : ℕ → R, (∀ i, ¬ IsUnit (f i)) → ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0

theorem prod_ofFn_succ (f : ℕ → R) (n : ℕ) :
    (List.ofFn (fun i : Fin (n + 1) => f i)).prod = (List.ofFn (fun i : Fin n => f i)).prod * f n := by
  rw [List.ofFn_succ', List.prod_concat]
  rfl

/-- A right Kasch element from T-nilpotence: otherwise `1, f₀, f₀ f₁, …` are all nonzero. -/
theorem exists_kasch_of_tnil [IsLocalRing R] (hT : TNil R) :
    ∃ s : R, s ≠ 0 ∧ ∀ j : R, ¬ IsUnit j → s * j = 0 := by
  by_contra hcon
  push Not at hcon
  -- every nonzero `s` has some nonunit `j` with `s j ≠ 0`
  have step : ∀ s : {s : R // s ≠ 0}, ∃ j : R, ¬ IsUnit j ∧ s.val * j ≠ 0 := fun s => hcon s.val s.property
  choose g hgU hg using step
  let nxt : {s : R // s ≠ 0} → {s : R // s ≠ 0} := fun s => ⟨s.val * g s, hg s⟩
  let st0 : {s : R // s ≠ 0} := ⟨1, one_ne_zero⟩
  let f : ℕ → R := fun n => g (nxt^[n] st0)
  have hprod : ∀ n, (nxt^[n] st0).val = (List.ofFn (fun i : Fin n => f i)).prod := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prod_ofFn_succ, ← ih, Function.iterate_succ_apply']
  obtain ⟨n, hn⟩ := hT f fun i => hgU _
  exact (nxt^[n + 1] st0).property (by rw [hprod]; exact hn)

/-- **Nakayama for left modules under T-nilpotence.**  If every nonunit `x` is `f + ∑ jₖ xₖ`
with `f ∈ F` and nonunits `jₖ, xₖ`, then every nonunit lies in `F`: otherwise one builds
`j₀ j₁ ⋯ jₙ mₙ ∉ F` for all `n`. -/
theorem mem_of_tnil [IsLocalRing R] (hT : TNil R) (F : Ideal R)
    (hF : ∀ x : R, ¬ IsUnit x → ∃ f ∈ F, ∃ l : List (R × R),
      (∀ q ∈ l, ¬ IsUnit q.1 ∧ ¬ IsUnit q.2) ∧ x = f + (l.map fun q => q.1 * q.2).sum) :
    ∀ x : R, ¬ IsUnit x → x ∈ F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀, hx₀F⟩ := hcon
  let St := {pm : R × R // ¬ IsUnit pm.2 ∧ pm.1 * pm.2 ∉ F}
  have step : ∀ s : St, ∃ j : R, ∃ s' : St, ¬ IsUnit j ∧ s'.val.1 = s.val.1 * j := by
    rintro ⟨⟨p, m⟩, hm, hpm⟩
    obtain ⟨f, hf, l, hl, rfl⟩ := hF m hm
    have : ∃ q ∈ l, p * (q.1 * q.2) ∉ F := by
      by_contra hall
      push Not at hall
      refine hpm ?_
      rw [mul_add]
      refine F.add_mem (F.mul_mem_left p hf) ?_
      rw [← List.sum_map_mul_left]
      refine list_sum_mem fun z hz => ?_
      obtain ⟨a, b, hq, rfl⟩ : ∃ a b, (a, b) ∈ l ∧ p * (a * b) = z := by
        simpa [List.map_map] using hz
      exact hall (a, b) hq
    obtain ⟨q, hq, hpq⟩ := this
    refine ⟨q.1, ⟨⟨p * q.1, q.2⟩, (hl q hq).2, by simpa [mul_assoc] using hpq⟩, (hl q hq).1, rfl⟩
  choose g nxt hgU hg using step
  let st0 : St := ⟨(1, x₀), hx₀, by simpa using hx₀F⟩
  let f : ℕ → R := fun n => g (nxt^[n] st0)
  have hprod : ∀ n, (nxt^[n] st0).val.1 = (List.ofFn (fun i : Fin n => f i)).prod := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prod_ofFn_succ, ← ih, Function.iterate_succ_apply', hg]
  obtain ⟨n, hn⟩ := hT f fun i => hgU _
  have h := (nxt^[n + 1] st0).property.2
  rw [hprod, hn, zero_mul] at h
  exact h F.zero_mem

section Konig

variable {n : ℕ} (u : Fin n → R)

/-- The monomial `u_{w₀} ⋯ u_{wₖ}`. -/
def word (w : List (Fin n)) : R := (w.map u).prod

theorem word_append (v w : List (Fin n)) : word u (v ++ w) = word u v * word u w := by
  simp [word, List.prod_append]

/-- **König's lemma** for the monomials: if `J` is T-nilpotent, all monomials of some length
vanish.  A prefix all of whose extensions of every length are somewhere nonzero has such a
one-letter extension (finite branching); iterating gives an infinite word all of whose prefixes
are nonzero, against T-nilpotence. -/
theorem exists_words_eq_zero (hU : ∀ i, ¬ IsUnit (u i)) (hT : TNil R) :
    ∃ N : ℕ, ∀ w : List (Fin n), w.length = N → word u w = 0 := by
  by_contra hcon
  push Not at hcon
  let Ext : List (Fin n) → Prop := fun w => ∀ k, ∃ v : List (Fin n), v.length = k ∧
    word u (w ++ v) ≠ 0
  have h0 : Ext [] := fun k => by
    obtain ⟨w, hw, hw0⟩ := hcon k
    exact ⟨w, hw, by simpa using hw0⟩
  have step : ∀ w : {w // Ext w}, ∃ i : Fin n, Ext (w.val ++ [i]) := by
    rintro ⟨w, hw⟩
    by_contra hall
    push Not at hall
    simp only [Ext, not_forall, not_exists, not_and, not_not] at hall
    choose kk hkk using hall
    obtain ⟨v, hvl, hv⟩ := hw (Finset.univ.sup kk + 1)
    cases v with
    | nil => simp at hvl
    | cons i v' =>
      have hle : kk i ≤ v'.length := by
        simp only [List.length_cons, add_left_inj] at hvl
        rw [hvl]
        exact Finset.le_sup (Finset.mem_univ i)
      apply hv
      have hsplit : w ++ i :: v' = (w ++ [i] ++ v'.take (kk i)) ++ v'.drop (kk i) := by
        simp
      rw [hsplit, word_append, hkk i _ (by simpa using hle), zero_mul]
  choose g hg using step
  let nxt : {w // Ext w} → {w // Ext w} := fun w => ⟨w.val ++ [g w], hg w⟩
  let st0 : {w // Ext w} := ⟨[], h0⟩
  let f : ℕ → R := fun k => u (g (nxt^[k] st0))
  have hprod : ∀ k, word u (nxt^[k] st0).val = (List.ofFn (fun i : Fin k => f i)).prod := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [prod_ofFn_succ, ← ih, Function.iterate_succ_apply']
      simp [word, nxt, f]
  obtain ⟨k, hk⟩ := hT f fun i => hU _
  obtain ⟨v, hv, hv0⟩ := (nxt^[k + 1] st0).property 0
  rw [List.length_eq_zero_iff.mp hv, List.append_nil, hprod] at hv0
  exact hv0 hk

/-- In a left duo ring every product of `k` elements of `∑ R uᵢ` lies in the left ideal spanned
by the monomials of length `k`. -/
theorem prod_mem_span_words (h84 : P_84.left R) (l : List R)
    (hl : ∀ a ∈ l, a ∈ Ideal.span (Set.range u)) :
    l.prod ∈ Ideal.span {z | ∃ w : List (Fin n), w.length = l.length ∧ z = word u w} := by
  induction l using List.reverseRecOn with
  | nil => exact Ideal.subset_span ⟨[], rfl, by simp [word]⟩
  | append_singleton l a ih =>
    rw [List.prod_append, List.prod_singleton]
    have ha := hl a (by simp)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ha
    have ih' := ih fun b hb => hl b (by simp [hb])
    suffices H : ∀ z ∈ Ideal.span {z | ∃ w : List (Fin n), w.length = l.length ∧ z = word u w},
        z * ∑ i, c i • u i ∈ Ideal.span {z | ∃ w : List (Fin n),
          w.length = (l ++ [∑ i, c i • u i]).length ∧ z = word u w} from H _ ih'
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      rw [Finset.mul_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      obtain ⟨c', hc'⟩ := duoL h84 (word u w) (c i)
      rw [smul_eq_mul, ← mul_assoc, hc', mul_assoc]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w ++ [i], by simp [hw], ?_⟩)
      simp [word]
    | zero => rw [zero_mul]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
    | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

end Konig

/-- Products of `N` elements of an ideal vanish ⟹ the ideal is nilpotent. -/
theorem isNilpotent_of_prod_eq_zero {I : Ideal R} {N : ℕ}
    (h : ∀ l : List R, (∀ a ∈ l, a ∈ I) → l.length = N → l.prod = 0) : IsNilpotent I := by
  let Z : ℕ → Ideal R := fun k =>
    { carrier := {x | ∀ l : List R, (∀ a ∈ l, a ∈ I) → l.length + k = N → x * l.prod = 0}
      add_mem' := fun {a b} ha hb l hl hlen => by
        rw [add_mul, ha l hl hlen, hb l hl hlen, add_zero]
      zero_mem' := fun l _ _ => zero_mul _
      smul_mem' := fun r x hx l hl hlen => by
        rw [smul_eq_mul, mul_assoc, hx l hl hlen, mul_zero] }
  have key : ∀ k, I ^ k ≤ Z k := by
    intro k
    induction k with
    | zero =>
      intro x _ l hl hlen
      rw [h l hl (by simpa using hlen), mul_zero]
    | succ k ih =>
      rw [Submodule.pow_succ]
      refine Ideal.mul_le.mpr fun r hr s hs l hl hlen => ?_
      have := ih hr (s :: l) (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hs
        · exact hl a ha) (by simp only [List.length_cons]; omega)
      rw [mul_assoc, ← List.prod_cons]
      exact this
  refine ⟨N, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro x hx
  have := key N hx [] (by simp) (by simp)
  simpa using this

namespace Setting

variable [IsLocalRing R] (σ : Setting R)

include σ in
/-- `J = ∑ uᵢ R + J2` for finitely many nonunits `uᵢ` (from `finite_U`). -/
theorem exists_finite_gen : ∃ (n : ℕ) (u : Fin n → R), (∀ i, ¬ IsUnit (u i)) ∧
    ∀ x : R, ¬ IsUnit x → ∃ c : Fin n → R, x - ∑ i, u i * c i ∈ J2 R := by
  have := σ.finite_U
  let bb := Module.finBasis (K R) (U R)
  choose g hg using fun i => Submodule.Quotient.mk_surjective (J2' R) (bb i)
  refine ⟨_, fun i => (g i).val.unop, fun i => mem_jac_op.mp (g i).property, fun x hx => ?_⟩
  have hxJ : op x ∈ Ring.jacobson Rᵐᵒᵖ := mem_jac_op.mpr (by simpa using hx)
  set X : U R := Submodule.Quotient.mk ⟨op x, hxJ⟩
  choose y hy using fun i => Ideal.Quotient.mk_surjective (bb.repr X i)
  have hX : X = (J2' R).mkQ (∑ i, y i • g i) := by
    conv_lhs => rw [← bb.sum_repr X]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hy, mk_smul_U, ← hg, map_smul, Submodule.mkQ_apply]
  have := (Submodule.Quotient.eq (J2' R)).mp hX
  refine ⟨fun i => (y i).unop, ?_⟩
  change (op x - (∑ i, y i • g i).val).unop ∈ J2 R at this
  simpa [Submodule.coe_sum, Finset.unop_sum] using this

include σ in
/-- Elements of `J2` are finite sums of products of two nonunits. -/
theorem exists_list_of_mem_J2 {y : R} (hy : y ∈ J2 R) : ∃ l : List (R × R),
    (∀ q ∈ l, ¬ IsUnit q.1 ∧ ¬ IsUnit q.2) ∧ y = (l.map fun q => q.1 * q.2).sum := by
  have key : ∀ z ∈ Ideal.span {z : Rᵐᵒᵖ | ∃ j j' : R, ¬ IsUnit j ∧ ¬ IsUnit j' ∧ z = op (j * j')},
      ∃ l : List (R × R), (∀ q ∈ l, ¬ IsUnit q.1 ∧ ¬ IsUnit q.2) ∧
        z.unop = (l.map fun q => q.1 * q.2).sum := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, j', hj, hj', rfl⟩ := hz
      exact ⟨[(j, j')], by simp [hj, hj'], by simp⟩
    | zero => exact ⟨[], by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨l, hl, hla⟩ := ha
      obtain ⟨l', hl', hlb⟩ := hb
      refine ⟨l ++ l', fun q hq => ?_, by simp [hla, hlb]⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact hl q hq
      · exact hl' q hq
    | smul c z _ hz =>
      obtain ⟨l, hl, hlz⟩ := hz
      refine ⟨l.map fun q => (q.1, q.2 * c.unop), fun q hq => ?_, ?_⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact ⟨(hl q' hq').1, nonunit_mul_right (hl q' hq').2 _⟩
      · rw [smul_eq_mul, unop_mul, hlz, ← List.sum_map_mul_right, List.map_map]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        simp [mul_assoc]
  simpa using key _ (J2_le_span σ.h91 hy)

include σ in
/-- With `J` left T-nilpotent, `R` is left Artinian (and `J` is
nilpotent). -/
theorem isArtinianRing (hT : TNil R) : IsArtinianRing R := by
  obtain ⟨n, u, hu, hgen⟩ := σ.exists_finite_gen
  set F : Ideal R := Ideal.span (Set.range u)
  have hJF : ∀ x : R, ¬ IsUnit x → x ∈ F := by
    refine mem_of_tnil hT F fun x hx => ?_
    obtain ⟨c, hc⟩ := hgen x hx
    obtain ⟨l, hl, hle⟩ := σ.exists_list_of_mem_J2 hc
    refine ⟨∑ i, u i * c i, ?_, l, hl, by rw [← hle, add_sub_cancel]⟩
    refine Ideal.sum_mem _ fun i _ => ?_
    obtain ⟨c', hc'⟩ := duoL σ.h84 (u i) (c i)
    rw [hc']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨N, hN⟩ := exists_words_eq_zero u hu hT
  have hnil : IsNilpotent (Ring.jacobson R) := by
    refine isNilpotent_of_prod_eq_zero (N := N) fun l hl hlen => ?_
    have := prod_mem_span_words u σ.h84 l fun a ha =>
      hJF a (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp (hl a ha))
    rw [hlen] at this
    have hspan : Ideal.span {z | ∃ w : List (Fin n), w.length = N ∧ z = word u w} = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro z ⟨w, hw, rfl⟩
      exact hN w hw
    rw [hspan] at this
    exact (Submodule.mem_bot R).mp this
  have : IsSemiprimaryRing R := ⟨inferInstance, hnil⟩
  have hJ : Ring.jacobson R = F := by
    refine le_antisymm (fun x hx => hJF x (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp hx))
      ((Ideal.span_le).mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr (hu i)
  have hfg : (Ring.jacobson R).FG := by
    rw [hJ]
    exact Submodule.fg_span (Set.finite_range u)
  have : IsNoetherianRing R := IsSemiprimaryRing.isNoetherianRing_iff_jacobson_fg.mpr hfg
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp this

end Setting

end DuoIN

end DartLean
