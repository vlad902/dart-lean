module

public import DartLean.Slop.FPF.SqFreeHull

@[expose] public section

/-! # Square-free two-sided ideals in left FPF rings

Let `R` be left FPF and suppose every square-zero element of `R` lies in `J(R)` (true for NI
rings and for left quasi-duo rings). Then every nonzero two-sided ideal `H` contains a nonzero
two-sided ideal `T` that is square free as a left module (`exists_sqFree_ideal`).

Proof (left modules throughout; `core L` is the largest two-sided ideal inside `L`).
1. `H` contains a nonzero square-free left ideal `U₀` (`exists_sqFree_le`). Take `D` maximal
   disjoint from `U₀`, so `R/D` is square free. Take `I ≤ H` maximal among two-sided ideals
   missing `core D`, and `U = I ∩ (U₀ + (H ∩ core D))`. Then `U ≤ I`, `D ∩ U = 0`, `D ⊕ U` is
   essential and `U` maps onto an essential submodule of `R/D`.
2. **Partition lemma** (`isEssentialIn_partition`): if `V ⊕ W` is essential in `U`, then the
   disjoint two-sided ideals `I ∩ core(D + V)` and `I ∩ core(D + W)` have essential sum in `I`.
   Otherwise a nonzero two-sided `J ≤ I` misses both; FPF gives `c, d` with `(D + V) c = 0`,
   `(D + W) d = 0` outside a prime `P ⊇ Z_J`, and `c t d` is killed by an essential left ideal
   (square-freeness of `U`), contradicting primeness.
3. FPF on `R/D ⊕ R/I` gives `1 = ∑ aᵢ cᵢ + b`, `D cᵢ = 0`, `I b = 0`, the `cᵢ` with zero joint
   kernel on `U`, and some `c₀ = cₖ` outside a prime `P ⊇ Z_I ∪ J(R)`. Processing the `cᵢ` one at a
   time, the partition separators `z` glue them into one `c = c(1 - z) + cᵢ z` that is injective on
   `U` and still `≡ c₀` modulo `P`. Thus `R/D ≅ R c`.
4. The only use of the square-zero hypothesis: if `c y = 0` then `(y t c)² = 0`, so `y R c ⊆ P`
   and `y ∈ P`. Hence the trace of `R/Rc ⊕ R/I` lies in `P`, so `I ∩ core(R c)` is a nonzero
   two-sided ideal inside `H`, square free as a left module because `R c ≅ R/D` is.

No published source is known; the proof is this project's own.
-/

namespace DartLean.FPFSqFree

open QCTypes

universe u

variable {R : Type u} [Ring R]

private theorem alg_left {a b c d z : R} (hac : a * c = 0) (had : a * d = 0)
    (hbcz : b * c * z = 0) (hbdz : b * d * z = 0) :
    (a + b) * (c * (1 - z) + d * z) = (a + b) * c := by
  have h : (a + b) * (c * (1 - z) + d * z) =
      a * c - a * c * z + a * d * z + (b * c - b * c * z + b * d * z) := by noncomm_ring
  rw [h, hac, had, hbcz, hbdz, add_mul, hac]; simp

private theorem alg_right {a b c d z : R} (hbc : b * c = 0) (hbd : b * d = 0)
    (hacz : a * c * z = a * c) (hadz : a * d * z = a * d) :
    (a + b) * (c * (1 - z) + d * z) = (a + b) * d := by
  have h : (a + b) * (c * (1 - z) + d * z) =
      a * c - a * c * z + a * d * z + (b * c - b * c * z + b * d * z) := by noncomm_ring
  rw [h, hbc, hbd, hacz, hadz, add_mul, hbd]; simp

/-- The image of `X` in `R ⧸ K` is essential when `K` is maximal disjoint from `X`. -/
theorem isEssential_map_mkQ {X K : Submodule R R}
    (hK : Maximal (fun K' : Submodule R R => Disjoint X K') K) : IsEssential (X.map K.mkQ) := by
  intro Y hY hcon
  set Y' := Y.comap K.mkQ
  have hdisj : Disjoint X Y' := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxX, hxY⟩
    have hmem : K.mkQ x ∈ X.map K.mkQ ⊓ Y := ⟨⟨x, hxX, rfl⟩, hxY⟩
    rw [hcon, Submodule.mem_bot] at hmem
    have hxK : x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hmem
    exact hK.1.le_bot ⟨hxX, hxK⟩
  have hKY : K ≤ Y' := fun k hk => by
    change K.mkQ k ∈ Y
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hk]
    exact Y.zero_mem
  have hY'K : Y' ≤ K := hK.2 hdisj hKY
  refine hY (eq_bot_iff.mpr fun y hy => ?_)
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K y
  exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero K).mpr (hY'K hy))

section Partition

variable (h79 : P_79.left R) {D U I : Submodule R R} (hI : TS I) (hDU : Disjoint D U)
  (hUI : U ≤ I) (hess : IsEssential (D ⊔ U)) (hIc : Disjoint I (core D)) (hU : SqFree U)

include hDU in
theorem disjoint_partition {V W : Submodule R R} (hV : V ≤ U) (hW : W ≤ U) (hVW : Disjoint V W)
    (hIc : Disjoint I (core D)) : Disjoint (I ⊓ core (D ⊔ V)) (I ⊓ core (D ⊔ W)) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  refine (Submodule.mem_bot R).mp (hIc.le_bot ⟨hx.1, fun r => ?_⟩)
  exact mem_of_mem_sup_of_mem_sup hDU hV hW hVW (hx.2 r) (hx'.2 r)

include h79 hI hDU hess hU in
theorem isEssentialIn_partition {V W : Submodule R R} (hV : V ≤ U) (hW : W ≤ U)
    (hVW : Disjoint V W) (hVWU : IsEssentialIn (V ⊔ W) U) :
    IsEssentialIn (I ⊓ core (D ⊔ V) ⊔ I ⊓ core (D ⊔ W)) I := by
  have hTSV : TS (I ⊓ core (D ⊔ V)) := hI.inf (TS.core _)
  have hTSW : TS (I ⊓ core (D ⊔ W)) := hI.inf (TS.core _)
  refine isEssentialIn_of_meets h79 (hTSV.sup hTSW) hI (sup_le inf_le_left inf_le_left)
    fun J hJ hJI hJ0 hcon => ?_
  obtain ⟨P, -, hP1, hZP, -, hprime⟩ := exists_prime (TS.Zid hJ) (one_not_mem_Zid hJ hJ0)
  have hrann : ∀ x : R, (∀ j ∈ J, j * x = 0) → x ∈ P := fun x hx => hZP (mem_Zid_of_rann hJ hx)
  have hdis : ∀ X : Submodule R R, X = V ∨ X = W → Disjoint J (core (D ⊔ X)) := by
    rintro X hX
    rw [Submodule.disjoint_def]
    intro x hxJ hxc
    have hxI := hJI hxJ
    have : x ∈ (I ⊓ core (D ⊔ V) ⊔ I ⊓ core (D ⊔ W)) ⊓ J := by
      refine ⟨?_, hxJ⟩
      rcases hX with rfl | rfl
      · exact Submodule.mem_sup_left ⟨hxI, hxc⟩
      · exact Submodule.mem_sup_right ⟨hxI, hxc⟩
    rwa [hcon, Submodule.mem_bot] at this
  obtain ⟨c, hc, hcP⟩ := exists_not_mem h79 (hdis V (.inl rfl)) hP1 hrann
  obtain ⟨d, hd, hdP⟩ := exists_not_mem h79 (hdis W (.inr rfl)) hP1 hrann
  have hall : IsEssential (D ⊔ (V ⊔ W)) := isEssential_sup_of_isEssentialIn hDU hVWU hess
  have hWV : Disjoint (D ⊔ W) V := disjoint_sup_left_of hDU hV hW hVW
  have hVW' : Disjoint (D ⊔ V) W := disjoint_sup_left_of hDU hW hV hVW.symm
  have hmem : ∀ t, c * t * d ∈ P := by
    intro t
    refine hZP ?_
    set f := mulR (c * t)
    have hess1 : IsEssentialIn (W ⊓ ((D ⊔ W) ⊔ V).comap f) W := by
      have h1 : IsEssential (((D ⊔ W) ⊔ V).comap f) := by
        refine essential_comap f (hall.mono (le_of_eq ?_))
        rw [sup_assoc, sup_comm W V]
      exact (isEssentialIn_top_iff.mpr h1).inf_of_le le_top
    have hG1 := isEssentialIn_comap_of_sqFree hU hV hW hVW hWV f hess1
    have hL : IsEssential ((W ⊓ (D ⊔ W).comap f) ⊔ (D ⊔ V)) := by
      have h2 := hG1.sup_right hVW'.symm
      have h3 : IsEssential (W ⊔ (D ⊔ V)) := hall.mono (le_of_eq (by
        rw [sup_comm W, sup_assoc]))
      exact isEssentialIn_top_iff.mp (h2.trans (isEssentialIn_top_iff.mpr h3))
    refine mem_Zid_of_isEssential hJ hL fun l hl => ?_
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hl
    have hw' : w * (c * t) ∈ D ⊔ W := by simpa [f] using hw.2
    have e1 : w * (c * t * d) = w * (c * t) * d := by noncomm_ring
    have e2 : y * (c * t * d) = y * c * t * d := by noncomm_ring
    rw [add_mul, e1, e2, hc y hy, hd _ hw']
    simp
  rcases hprime c d hmem with h | h
  · exact hcP h
  · exact hdP h

include hDU hUI hess hU in
/-- If `1 = ∑ aᵢ cᵢ + b` with `D cᵢ = 0` and `I b = 0`, the maps
`u ↦ u cᵢ` have zero joint kernel on `U`. -/
theorem eq_zero_of_forall_mul_eq_zero {n : ℕ} (a c : Fin n → R) (b : R)
    (hc : ∀ i, ∀ x ∈ D, x * c i = 0) (hb : ∀ x ∈ I, x * b = 0) (hsum : ∑ i, a i * c i + b = 1)
    {u : R} (hu : u ∈ U) (huc : ∀ i, u * c i = 0) : u = 0 := by
  classical
  set K : Submodule R R := U ⊓ Finset.univ.inf fun i => LinearMap.ker (mulR (c i))
  have huK : u ∈ K := ⟨hu, by simp [huc]⟩
  by_contra hu0
  have hK0 : K ≠ ⊥ := fun h => hu0 (by rw [h] at huK; exact huK)
  have hKU : K ≤ U := inf_le_left
  have hKc : ∀ x ∈ K, ∀ i, x * c i = 0 := fun x hx i => by
    have := (Finset.inf_le (f := fun i => LinearMap.ker (mulR (c i))) (Finset.mem_univ i)) hx.2
    simpa using this
  obtain ⟨W, hWU, hKW, hKWU⟩ := exists_compl_in hKU
  have hall : IsEssential (D ⊔ (K ⊔ W)) := isEssential_sup_of_isEssentialIn hDU hKWU hess
  have hDKW : Disjoint (D ⊔ K) W := disjoint_sup_left_of hDU hWU hKU hKW.symm
  have hi : ∀ i ∈ Finset.univ,
      IsEssentialIn (K ⊓ (D ⊔ K).comap (mulR (a i))) K := by
    intro i _
    refine isEssentialIn_comap_of_sqFree hU hWU hKU hKW.symm hDKW _ ?_
    have h1 : IsEssential (((D ⊔ K) ⊔ W).comap (mulR (a i))) :=
      essential_comap _ (hall.mono (le_of_eq (sup_assoc D K W).symm))
    exact (isEssentialIn_top_iff.mpr h1).inf_of_le le_top
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_isEssentialIn (isEssentialIn_finset_inf _ _ hi) hK0
  apply hx0
  have hxa : ∀ i, x * a i * c i = 0 := by
    intro i
    have := (Finset.inf_le (f := fun i => (D ⊔ K).comap (mulR (a i))) (Finset.mem_univ i)) hx.2
    obtain ⟨y, hy, k, hk, hyk⟩ := Submodule.mem_sup.mp (by simpa using this)
    rw [← hyk, add_mul, hc i y hy, hKc k hk i, add_zero]
  calc x = x * (∑ i, a i * c i + b) := by rw [hsum, mul_one]
    _ = 0 := by
      rw [mul_add, Finset.mul_sum, hb x (hUI (hKU hx.1)), add_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, hxa i]

end Partition

section Glue

variable (h79 : P_79.left R) {D U I P V₀ : Submodule R R} (hI : TS I) (hDU : Disjoint D U)
  (hUI : U ≤ I) (hess : IsEssential (D ⊔ U)) (hIc : Disjoint I (core D)) (hU : SqFree U)
  (c₀ : R)

/-- The invariant of the gluing induction. -/
structure GlueInv (c : R) (V K Vs Ks : Submodule R R) : Prop where
  hc : ∀ x ∈ D, x * c = 0
  hV : V ≤ U
  hK : K ≤ U
  hVK : Disjoint V K
  hVKU : IsEssentialIn (V ⊔ K) U
  hV₀ : V₀ ≤ V
  hVs : IsEssentialIn Vs V
  hinj : ∀ x ∈ Vs, x * c = 0 → x = 0
  hKs : IsEssentialIn Ks K
  hkill : ∀ x ∈ Ks, x * c = 0
  hP : c - c₀ ∈ P

include h79 hI hDU hUI hess hIc hU in
/-- One gluing step: absorb one more trace element `d`. -/
theorem GlueInv.step (hA₀ : ∀ y : R, (∀ a ∈ I ⊓ core (D ⊔ V₀), a * y = 0) → y ∈ P)
    {c : R} {V K Vs Ks : Submodule R R}
    (h : GlueInv (D := D) (U := U) (P := P) (V₀ := V₀) c₀ c V K Vs Ks) (d : R)
    (hd : ∀ x ∈ D, x * d = 0) :
    ∃ (c' : R) (V' K' Vs' Ks' : Submodule R R),
      GlueInv (D := D) (U := U) (P := P) (V₀ := V₀) c₀ c' V' K' Vs' Ks' ∧ K' ≤ K ∧
      ∀ x ∈ K', x * d = 0 := by
  set K₁ := K ⊓ LinearMap.ker (mulR d)
  have hK₁K : K₁ ≤ K := inf_le_left
  obtain ⟨V₁, hV₁K, hK₁V₁, hK₁V₁K⟩ := exists_compl_in hK₁K
  set W := V ⊔ K₁
  have hV₁U : V₁ ≤ U := hV₁K.trans h.hK
  have hWU : W ≤ U := sup_le h.hV (hK₁K.trans h.hK)
  have hVV₁ : Disjoint V V₁ := h.hVK.mono_right hV₁K
  have hV₁W : Disjoint V₁ W := by
    rw [Submodule.disjoint_def]
    intro x hx hxW
    obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp hxW
    have hvK : v ∈ K := by
      have : v = (v + k) - k := by abel
      rw [this]; exact K.sub_mem (hV₁K hx) (hK₁K hk)
    have hv0 : v = 0 := (Submodule.mem_bot R).mp (h.hVK.le_bot ⟨hv, hvK⟩)
    subst hv0
    rw [zero_add] at hx ⊢
    exact (Submodule.mem_bot R).mp (hK₁V₁.le_bot ⟨hk, hx⟩)
  have hess3 : IsEssentialIn (V ⊔ (K₁ ⊔ V₁)) U := by
    have := (hK₁V₁K.sup_right h.hVK.symm).trans (sup_comm V K ▸ h.hVKU)
    rwa [sup_comm] at this
  have hV₁WU : IsEssentialIn (V₁ ⊔ W) U := by
    have : V₁ ⊔ W = V ⊔ (K₁ ⊔ V₁) := by
      simp only [W]; rw [sup_comm V₁, sup_assoc]
    rw [this]; exact hess3
  set A := I ⊓ core (D ⊔ V₁)
  set B := I ⊓ core (D ⊔ W)
  have hAB : Disjoint A B := disjoint_partition hDU hV₁U hWU hV₁W hIc
  have hABI : IsEssentialIn (A ⊔ B) I :=
    isEssentialIn_partition h79 hI hDU hess hU hV₁U hWU hV₁W hV₁WU
  have hTSA : TS A := hI.inf (TS.core _)
  have hTSB : TS B := hI.inf (TS.core _)
  obtain ⟨z, hzA, hzB⟩ := exists_separator h79 hTSA hTSB hAB
  set c' := c * (1 - z) + d * z
  -- `c'` agrees with `c` on the `W`-part and with `d` on the `V₁`-part.
  have hF1 : ∀ x ∈ W ⊓ (A ⊔ B), x * c' = x * c := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx.2
    have haD : a ∈ D := by
      refine mem_of_mem_sup_of_mem_sup hDU hV₁U hWU hV₁W (by simpa using ha.2 1) ?_
      have : a = (a + b) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hx.1) (by simpa using hb.2 1)
    exact alg_left (h.hc a haD) (hd a haD) (hzB _ (hTSB b hb c)) (hzB _ (hTSB b hb d))
  have hF2 : ∀ x ∈ V₁ ⊓ (A ⊔ B), x * c' = x * d := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx.2
    have hbD : b ∈ D := by
      refine mem_of_mem_sup_of_mem_sup hDU hV₁U hWU hV₁W ?_ (by simpa using hb.2 1)
      have : b = (a + b) - a := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hx.1) (by simpa using ha.2 1)
    exact alg_right (h.hc b hbD) (hd b hbD) (hzA _ (hTSA a ha c)) (hzA _ (hTSA a ha d))
  have hVI : V ≤ I := h.hV.trans hUI
  have hV₁I : V₁ ≤ I := hV₁U.trans hUI
  have hK₁I : K₁ ≤ I := (hK₁K.trans h.hK).trans hUI
  set X := Vs ⊓ (V ⊓ (A ⊔ B))
  set Y := V₁ ⊓ (A ⊔ B)
  have hX : IsEssentialIn X V := IsEssentialIn.inf' h.hVs (hABI.inf_of_le hVI)
  have hY : IsEssentialIn Y V₁ := hABI.inf_of_le hV₁I
  refine ⟨c', V ⊔ V₁, K₁, X ⊔ Y, (K₁ ⊓ Ks) ⊓ (K₁ ⊓ (A ⊔ B)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, hK₁K, fun x hx => by simpa [K₁] using hx.2⟩
  · intro x hx
    rw [mul_add, ← mul_assoc, ← mul_assoc, h.hc x hx, hd x hx, zero_mul, zero_mul, add_zero]
  · exact sup_le h.hV hV₁U
  · exact hK₁K.trans h.hK
  · rw [Submodule.disjoint_def]
    intro x hx hxK
    obtain ⟨v, hv, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hx
    have hvK : v ∈ K := by
      have : v = (v + v₁) - v₁ := by abel
      rw [this]; exact K.sub_mem (hK₁K hxK) (hV₁K hv₁)
    have hv0 : v = 0 := (Submodule.mem_bot R).mp (h.hVK.le_bot ⟨hv, hvK⟩)
    subst hv0
    rw [zero_add] at hxK ⊢
    exact (Submodule.mem_bot R).mp (hK₁V₁.le_bot ⟨hxK, hv₁⟩)
  · have : V ⊔ V₁ ⊔ K₁ = V ⊔ (K₁ ⊔ V₁) := by rw [sup_assoc, sup_comm V₁]
    rw [this]; exact hess3
  · exact h.hV₀.trans le_sup_left
  · exact hX.sup_disjoint hY hVV₁
  · intro x hx hx0
    obtain ⟨y, hy, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hx
    have hyW : y ∈ W ⊓ (A ⊔ B) := ⟨Submodule.mem_sup_left (hX.le hy), hy.2.2⟩
    rw [add_mul, hF1 y hyW, hF2 y₁ hy₁] at hx0
    have hinjc : Set.InjOn (mulR c) X := by
      intro p hp q hq hpq
      have := h.hinj (p - q) (Vs.sub_mem hp.1 hq.1) (by
        rw [sub_mul]; exact sub_eq_zero.mpr (by simpa using hpq))
      exact sub_eq_zero.mp this
    have hinjd : Set.InjOn (mulR d) Y := by
      intro p hp q hq hpq
      have hpq' : (p - q) * d = 0 := by rw [sub_mul]; exact sub_eq_zero.mpr (by simpa using hpq)
      have hmem : p - q ∈ K₁ ⊓ V₁ :=
        ⟨⟨hV₁K (V₁.sub_mem hp.1 hq.1), by simpa using hpq'⟩, V₁.sub_mem hp.1 hq.1⟩
      rw [hK₁V₁.eq_bot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    obtain ⟨h1, h2⟩ := eq_zero_of_add_eq_zero hU (hX.le.trans h.hV) (hY.le.trans hV₁U)
      (hVV₁.mono hX.le hY.le) (mulR c) (mulR d) hinjc hinjd hy hy₁ (by simpa using hx0)
    rw [h1, h2, add_zero]
  · exact IsEssentialIn.inf' (h.hKs.inf_of_le hK₁K) (hABI.inf_of_le hK₁I)
  · intro x hx
    have hxW : x ∈ W ⊓ (A ⊔ B) := ⟨Submodule.mem_sup_right hx.1.1, hx.2.2⟩
    rw [hF1 x hxW, h.hkill x hx.1.2]
  · have hzP : z ∈ P := hA₀ z fun a ha => hzB a
      ⟨ha.1, core_mono (sup_le_sup_left (h.hV₀.trans le_sup_left) D) ha.2⟩
    have : c' - c₀ = (c - c₀) + (d - c) * z := by simp only [c']; noncomm_ring
    rw [this]
    exact P.add_mem h.hP (P.smul_mem (d - c) hzP)

end Glue

/-- **Square-free two-sided ideals.**  Over a left FPF ring in which every square-zero element
lies in the Jacobson radical, every nonzero two-sided ideal `H` contains a nonzero two-sided ideal
which is square free as a left module. -/
theorem exists_sqFree_ideal (h79 : P_79.left R)
    (hJ : ∀ u : R, u * u = 0 → u ∈ Ring.jacobson R) {H : Submodule R R} (hH : TS H)
    (hH0 : H ≠ ⊥) : ∃ T ≤ H, TS T ∧ T ≠ ⊥ ∧ SqFree T := by
  classical
  -- Step 1: `U₀`, `D`, `I`, `U`.
  obtain ⟨U₀, hU₀H, hU₀0, hU₀⟩ := exists_sqFree_le h79 hH0
  obtain ⟨D, hD⟩ := exists_maximal_disjoint U₀
  set q := D.mkQ
  have hqU₀ : Set.InjOn q U₀ := by
    intro x hx y hy hxy
    have : x - y ∈ D := (Submodule.Quotient.eq D).mp hxy
    exact sub_eq_zero.mp ((Submodule.mem_bot R).mp
      (hD.1.le_bot ⟨U₀.sub_mem hx hy, this⟩))
  have hqess : IsEssential (U₀.map q) := isEssential_map_mkQ hD
  have hsqD : SqFree (⊤ : Submodule R (R ⧸ D)) :=
    SqFree.of_isEssentialIn (SqFree.map_of_injOn hU₀ q hqU₀) (isEssentialIn_top_iff.mpr hqess)
  obtain ⟨I, -, hImax⟩ := exists_maximal_TS (H := H) (X := core D) TS.bot bot_le
    disjoint_bot_left
  obtain ⟨hI, hIH, hIc⟩ := hImax.1
  set HC := H ⊓ core D
  have hTSHC : TS HC := hH.inf (TS.core D)
  have hIHC : IsEssentialIn (I ⊔ HC) H := by
    refine isEssentialIn_of_meets h79 (hI.sup hTSHC) hH (sup_le hIH inf_le_left)
      fun J hJ hJH hJ0 hcon => ?_
    have hIJ : Disjoint I J := by
      rw [disjoint_iff]
      exact le_bot_iff.mp (hcon ▸ inf_le_inf_right J le_sup_left)
    have hnot : ¬ Disjoint (I ⊔ J) (core D) := by
      intro hd
      have hle : I ⊔ J ≤ I := hImax.2 ⟨hI.sup hJ, sup_le hIH hJH, hd⟩ le_sup_left
      exact hJ0 (hIJ.symm.eq_bot_of_le (le_sup_right.trans hle))
    obtain ⟨x, ⟨hxIJ, hxc⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (disjoint_iff.not.mp hnot)
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hxIJ
    obtain ⟨z, hzJ, hzI⟩ := exists_separator h79 hJ hI hIJ.symm
    have hjc : j ∈ core D := by
      have := TS.core D _ hxc z
      rwa [add_mul, hzI i hi, hzJ j hj, zero_add] at this
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [add_zero] at hx0 hxc
      exact hx0 ((Submodule.mem_bot R).mp (hIc.le_bot ⟨hi, hxc⟩))
    have : j ∈ (I ⊔ HC) ⊓ J := ⟨Submodule.mem_sup_right ⟨hJH hj, hjc⟩, hj⟩
    rw [hcon, Submodule.mem_bot] at this
    exact hj0 this
  set U := I ⊓ (U₀ ⊔ HC)
  have hUI : U ≤ I := inf_le_left
  have hDU : Disjoint D U := by
    rw [Submodule.disjoint_def]
    intro x hxD hxU
    obtain ⟨u, hu, h, hh, hx⟩ := Submodule.mem_sup.mp hxU.2
    have hhD : h ∈ D := core_le D hh.2
    have hu0 : u = 0 := by
      have : u = x - h := by rw [← hx]; abel
      exact (Submodule.mem_bot R).mp (hD.1.le_bot ⟨hu, this ▸ D.sub_mem hxD hhD⟩)
    subst hu0
    rw [zero_add] at hx
    subst hx
    exact (Submodule.mem_bot R).mp (hIc.le_bot ⟨hxU.1, hh.2⟩)
  have hqU : Set.InjOn q U := by
    intro x hx y hy hxy
    have : x - y ∈ D := (Submodule.Quotient.eq D).mp hxy
    exact sub_eq_zero.mp ((Submodule.mem_bot R).mp (hDU.le_bot ⟨this, U.sub_mem hx hy⟩))
  have hUess : IsEssential (U.map q) := by
    have h1 : IsEssentialIn ((U₀ ⊓ (I ⊔ HC)).map q) (U₀.map q) :=
      isEssentialIn_map_of_injOn q hqU₀ (hIHC.inf_of_le hU₀H)
    have h2 : (U₀ ⊓ (I ⊔ HC)).map q ≤ U.map q := by
      rintro _ ⟨u, ⟨hu, hIH'⟩, rfl⟩
      obtain ⟨i, hi, h, hh, rfl⟩ := Submodule.mem_sup.mp hIH'
      refine ⟨i, ⟨hi, ?_⟩, ?_⟩
      · have : i = (i + h) - h := by abel
        rw [this]; exact Submodule.sub_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hh)
      · change D.mkQ i = D.mkQ (i + h)
        have h0 : D.mkQ h = 0 := (Submodule.Quotient.mk_eq_zero D).mpr (core_le D hh.2)
        rw [map_add, h0, add_zero]
    have h3 : U.map q ≤ U₀.map q := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, h, hh, rfl⟩ := Submodule.mem_sup.mp hx.2
      refine ⟨u, hu, ?_⟩
      change D.mkQ u = D.mkQ (u + h)
      have h0 : D.mkQ h = 0 := (Submodule.Quotient.mk_eq_zero D).mpr (core_le D hh.2)
      rw [map_add, h0, add_zero]
    exact isEssentialIn_top_iff.mp
      ((h1.mono_left h2 h3).trans (isEssentialIn_top_iff.mpr hqess))
  have hessDU : IsEssential (D ⊔ U) := by
    rw [← Submodule.comap_map_mkQ]; exact essential_comap _ hUess
  have hU : SqFree U := SqFree.of_map_injOn q hqU (hsqD.mono le_top)
  have hI0 : I ≠ ⊥ := by
    intro hI0
    have hU0 : U = ⊥ := le_bot_iff.mp (hI0 ▸ hUI)
    rw [hU0, sup_bot_eq] at hessDU
    exact hessDU U₀ hU₀0 (inf_comm D U₀ ▸ hD.1.eq_bot)
  -- Step 3: the prime `P` and the trace elements.
  obtain ⟨P, -, hP1, hZP, hJP, hprime⟩ := exists_prime (TS.Zid hI) (one_not_mem_Zid hI hI0)
  have hrannI : ∀ x : R, (∀ i ∈ I, i * x = 0) → x ∈ P := fun x hx => hZP (mem_Zid_of_rann hI hx)
  obtain ⟨n, s₁, z₁, s₂, z₂, h₁, h₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 D I fun r hrD hrI => by
      have := hIc.le_bot ⟨by simpa using hrI 1, hrD⟩
      exact (Submodule.mem_bot R).mp this
  set b := ∑ i, s₂ i * z₂ i
  have hb : ∀ x ∈ I, x * b = 0 := by
    intro x hx
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, h₂ i _ (hI x hx (s₂ i))]
  have hsum' : ∑ i, s₁ i * z₁ i + b = 1 := by rw [← Finset.sum_add_distrib, hsum]
  obtain ⟨k, hk⟩ : ∃ k, z₁ k ∉ P := by
    by_contra hcon
    push Not at hcon
    apply hP1
    rw [← hsum']
    exact P.add_mem (Submodule.sum_mem _ fun i _ => P.smul_mem _ (hcon i)) (hrannI b hb)
  set c₀ := z₁ k
  have hc₀ : ∀ x ∈ D, x * c₀ = 0 := h₁ k
  -- The initial state.
  set K₀ := U ⊓ LinearMap.ker (mulR c₀)
  have hK₀c : ∀ x ∈ K₀, x * c₀ = 0 := fun x hx => by simpa using hx.2
  obtain ⟨V₀, hV₀U, hK₀V₀, hK₀V₀U⟩ := exists_compl_in (inf_le_left : K₀ ≤ U)
  have hA₀ : ∀ y : R, (∀ a ∈ I ⊓ core (D ⊔ V₀), a * y = 0) → y ∈ P := by
    intro y hy
    have hess₀ := isEssentialIn_partition h79 hI hDU hessDU hU hV₀U inf_le_left
      hK₀V₀.symm (sup_comm K₀ V₀ ▸ hK₀V₀U)
    have hmem : ∀ t, y * t * c₀ ∈ P := by
      intro t
      refine hZP ⟨_, hess₀, fun l hl => ?_⟩
      obtain ⟨a, ha, b', hb', rfl⟩ := Submodule.mem_sup.mp hl
      have hb'' : b' * y * t ∈ D ⊔ K₀ := by
        simpa [mul_assoc] using hb'.2 (y * t)
      obtain ⟨d, hd, k', hk', hdk⟩ := Submodule.mem_sup.mp hb''
      have e1 : a * (y * t * c₀) = a * y * t * c₀ := by noncomm_ring
      have e2 : b' * (y * t * c₀) = b' * y * t * c₀ := by noncomm_ring
      rw [add_mul, e1, e2, hy a ha, ← hdk, add_mul, hc₀ d hd, hK₀c k' hk']
      simp
    rcases hprime y c₀ hmem with h | h
    · exact h
    · exact absurd h hk
  have hrefl : ∀ X : Submodule R R, IsEssentialIn X X := fun X =>
    ⟨le_rfl, fun K hK h => by rwa [inf_eq_right.mpr hK]⟩
  have hinit : GlueInv (D := D) (U := U) (P := P) (V₀ := V₀) c₀ c₀ V₀ K₀ V₀ K₀ :=
    { hc := hc₀, hV := hV₀U, hK := inf_le_left, hVK := hK₀V₀.symm,
      hVKU := sup_comm K₀ V₀ ▸ hK₀V₀U, hV₀ := le_rfl, hVs := hrefl V₀,
      hinj := fun x hx hx0 => (Submodule.mem_bot R).mp
        (hK₀V₀.le_bot ⟨⟨hV₀U hx, by simpa using hx0⟩, hx⟩),
      hKs := hrefl K₀, hkill := hK₀c, hP := by rw [sub_self]; exact P.zero_mem }
  have hind : ∀ s : Finset (Fin n), ∃ (c : R) (V K Vs Ks : Submodule R R),
      GlueInv (D := D) (U := U) (P := P) (V₀ := V₀) c₀ c V K Vs Ks ∧
        ∀ i ∈ s, ∀ x ∈ K, x * z₁ i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨c₀, V₀, K₀, V₀, K₀, hinit, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s _ ih =>
      obtain ⟨c, V, K, Vs, Ks, hInv, hs⟩ := ih
      obtain ⟨c', V', K', Vs', Ks', hInv', hK'K, hK'd⟩ :=
        hInv.step h79 hI hDU hUI hessDU hIc hU c₀ hA₀ (z₁ i) (h₁ i)
      refine ⟨c', V', K', Vs', Ks', hInv', fun j hj x hx => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hK'd x hx
      · exact hs j hj x (hK'K hx)
  obtain ⟨c, V, K, Vs, Ks, hInv, hKz⟩ := hind Finset.univ
  have hK0 : K = ⊥ := eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr
    (eq_zero_of_forall_mul_eq_zero hDU hUI hessDU hU s₁ z₁ b h₁ hb hsum' (hInv.hK hx)
      fun i => hKz i (Finset.mem_univ i) x hx)
  have hVsU : IsEssentialIn Vs U := by
    have := hInv.hVKU
    rw [hK0, sup_bot_eq] at this
    exact hInv.hVs.trans this
  have hcinj : ∀ u ∈ U, u * c = 0 → u = 0 := by
    intro u hu huc
    by_contra hu0
    obtain ⟨r, hr0, hrVs⟩ := exists_smul_mem_of_isEssentialIn hVsU hu hu0
    exact hr0 (hInv.hinj _ hrVs (by rw [smul_eq_mul, mul_assoc, huc, mul_zero]))
  have hcP : c ∉ P := by
    intro hc
    apply hk
    have := P.sub_mem hc hInv.hP
    rwa [sub_sub_cancel] at this
  -- Step 4: `R/D ≅ R c` and the ideal `T`.
  have hDc : D ≤ LinearMap.ker (mulR c) := fun x hx => by simpa using hInv.hc x hx
  set μ := D.liftQ (mulR c) hDc
  have hμ : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨y, ⟨⟨u, hu, rfl⟩, hyk⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hUess _ hne)
    apply hy0
    have : u * c = 0 := by simpa [μ, q] using hyk
    rw [hcinj u hu this, map_zero]
  have hsqμ : SqFree (LinearMap.range μ) := by
    rw [← Submodule.map_top]; exact SqFree.map_of_injOn hsqD μ hμ.injOn
  have hcμ : c ∈ LinearMap.range μ := ⟨q 1, by simp [μ, q]⟩
  refine ⟨I ⊓ core (LinearMap.range μ), inf_le_left.trans hIH, hI.inf (TS.core _), ?_,
    hsqμ.mono (inf_le_right.trans (core_le _))⟩
  intro hT0
  obtain ⟨c', hc', hc'P⟩ := exists_not_mem h79 (disjoint_iff.mpr hT0) hP1 hrannI
  have hcc' : c * c' = 0 := hc' c hcμ
  rcases hprime c' c (fun t => hJP (hJ _ (by
    calc c' * t * c * (c' * t * c) = c' * t * (c * c') * t * c := by noncomm_ring
      _ = 0 := by rw [hcc']; noncomm_ring))) with h | h
  · exact hc'P h
  · exact hcP h

end DartLean.FPFSqFree
