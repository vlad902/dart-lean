module

public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.CommutativeAlgebra.GoldmanNotDimTwo
public import DartLean.Slop.Valuation.FGCSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_101045` — Goldman domain ∧ Mori domain ⟹ semilocal

**Citation.**  V. Barucci, *Mori domains*, in S. T. Chapman, S. Glaz (eds.), *Non-Noetherian
Commutative Ring Theory*, Kluwer (2000), 57–73: Theorem 3.3 (a), (b) (maximal divisorial ideals are
prime; a nonzero nonunit lies in finitely many of them) and Theorem 4.2 (finitely many maximal
divisorial ideals ⟹ semilocal).  In a Goldman domain the witness `u` lies in every nonzero prime,
hence in every maximal divisorial ideal, so Theorem 3.3 (b) applied to `u` makes `Dm(A)` finite
(for a field `Dm(A) = ∅`).

**Proof here** (self-contained, with divisorial ideals expressed inside `R`, as in `P_122`).
Let `u ≠ 0` lie in every nonzero prime.
1. Every nonzero proper divisorial ideal lies in a *maximal divisorial* ideal (ACC), and a maximal
   divisorial ideal `P` is prime: for `a ∉ P`, `(P : a)` is a proper divisorial ideal containing
   `P` (`isMaxDiv_isPrime`).  So `u ∈ P`.
2. Divisorial ideals containing `u` satisfy DCC: `I ↦ (uR : I)` is a strictly antitone map into
   the nonzero divisorial ideals, because `(uR : (uR : I)) = I` (`mem_of_forall_ucol`).
3. A minimal finite intersection `I₀ = P₁ ∩ ⋯ ∩ Pₙ` of maximal divisorial ideals lies in every
   maximal divisorial `P` (minimality against `I₀ ∩ P`), so some `Pᵢ ⊆ P`, i.e. `P = Pᵢ`: there are
   finitely many maximal divisorial ideals.
4. A nonzero maximal ideal `m` not among them avoids all `Pᵢ` and `⊥`, so by prime avoidance
   contains `a ≠ 0` outside every `Pᵢ`; but `aR` is a proper nonzero divisorial ideal, contained in
   some maximal divisorial ideal.  So `Max R ⊆ {P₁, …, Pₙ, ⊥}` is finite and `R` is semilocal.
-/

namespace GoldmanMori

variable {R : Type u} [CommRing R]

theorem isDivisorialIdeal_iInf {ι : Sort*} (f : ι → Ideal R) (h : ∀ i, IsDivisorialIdeal (f i)) :
    IsDivisorialIdeal (⨅ i, f i) := by
  intro x hx
  rw [Submodule.mem_iInf]
  intro i
  exact h i x fun a b hb hab => hx a b hb fun j hj => hab j ((Submodule.mem_iInf _).mp hj i)

theorem isDivisorialIdeal_top : IsDivisorialIdeal (⊤ : Ideal R) := fun _ _ => Submodule.mem_top

theorem isDivisorialIdeal_inf {I J : Ideal R} (hI : IsDivisorialIdeal I)
    (hJ : IsDivisorialIdeal J) : IsDivisorialIdeal (I ⊓ J) := by
  rw [inf_eq_iInf]
  exact isDivisorialIdeal_iInf _ fun b => by cases b <;> assumption

theorem isDivisorialIdeal_span_singleton {a : R} (ha : a ≠ 0) :
    IsDivisorialIdeal (Ideal.span {a}) := by
  intro x hx
  rw [Ideal.mem_span_singleton]
  simpa using hx 1 a ha fun i hi => by simpa using Ideal.mem_span_singleton.mp hi

/-- The colon ideal `(P : a)` of a divisorial ideal is divisorial. -/
theorem isDivisorialIdeal_colon {P : Ideal R} (hP : IsDivisorialIdeal P) (a : R) :
    IsDivisorialIdeal (P.colon {a}) := by
  intro x hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  refine hP _ fun a' b hb hdvd => ?_
  have := hx (a' * a) b hb fun i hi => by
    have := hdvd _ (Submodule.mem_colon_singleton.mp hi)
    rw [smul_eq_mul] at this
    convert this using 1
    ring
  convert this using 1
  ring

/-- `P` is a maximal (proper, nonzero) divisorial ideal. -/
def IsMaxDiv (P : Ideal R) : Prop :=
  P ≠ ⊥ ∧ P ≠ ⊤ ∧ IsDivisorialIdeal P ∧ ∀ Q : Ideal R, IsDivisorialIdeal Q → Q ≠ ⊤ → P ≤ Q → Q = P

theorem IsMaxDiv.isPrime {P : Ideal R} (hP : IsMaxDiv P) : P.IsPrime := by
  obtain ⟨-, htop, hdiv, hmax⟩ := hP
  refine ⟨htop, fun {a b} hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hle : P ≤ P.colon {a} := fun r hr => by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact P.mul_mem_right a hr
  have hne : P.colon {a} ≠ ⊤ := fun h => ha (by
    have : (1 : R) ∈ P.colon {a} := h ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp this)
  have heq := hmax _ (isDivisorialIdeal_colon hdiv a) hne hle
  apply hb
  rw [← heq, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  exact hab

theorem exists_isMaxDiv (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I})
    {I : Ideal R} (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) (hI : IsDivisorialIdeal I) :
    ∃ P, IsMaxDiv P ∧ I ≤ P := by
  obtain ⟨M, ⟨hIM, hMtop⟩, hmin⟩ := hwf.has_min
    {J : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} | I ≤ J.val ∧ J.val ≠ ⊤}
    ⟨⟨I, hI0, hI⟩, le_rfl, hItop⟩
  refine ⟨M.val, ⟨M.property.1, hMtop, M.property.2, fun Q hQ hQtop hMQ => ?_⟩, hIM⟩
  have hQ0 : Q ≠ ⊥ := fun h => hI0 (le_bot_iff.mp (h ▸ hIM.trans hMQ))
  by_contra hne
  exact hmin ⟨Q, hQ0, hQ⟩ ⟨hIM.trans hMQ, hQtop⟩
    (show M < (⟨Q, hQ0, hQ⟩ : {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) from
      lt_of_le_of_ne hMQ fun h => hne (congrArg Subtype.val h).symm)

/-- `(uR : I) = {r | ∀ i ∈ I, u ∣ i * r}`. -/
def ucol (u : R) (I : Ideal R) : Ideal R := ⨅ i : I, (Ideal.span {u}).colon {(i : R)}

theorem mem_ucol {u r : R} {I : Ideal R} : r ∈ ucol u I ↔ ∀ i ∈ I, u ∣ i * r := by
  simp [ucol, Submodule.mem_iInf, Submodule.mem_colon_singleton, Ideal.mem_span_singleton,
    mul_comm]

variable [IsDomain R]

/-- `(uR : (uR : I)) ⊆ I` for a divisorial `I ∋ u`. -/
theorem mem_of_forall_ucol {u : R} (hu : u ≠ 0) {I : Ideal R} (hI : IsDivisorialIdeal I)
    (huI : u ∈ I) {x : R} (hx : ∀ r ∈ ucol u I, u ∣ x * r) : x ∈ I := by
  refine hI x fun a b hb hab => ?_
  obtain ⟨r, hr⟩ := hab u huI
  have hrmem : r ∈ ucol u I := mem_ucol.mpr fun i hi => by
    obtain ⟨s, hs⟩ := hab i hi
    refine ⟨s, mul_left_cancel₀ hb ?_⟩
    calc b * (i * r) = i * (a * u) := by rw [hr]; ring
      _ = u * (a * i) := by ring
      _ = b * (u * s) := by rw [hs]; ring
  obtain ⟨t, ht⟩ := hx r hrmem
  refine ⟨t, mul_right_cancel₀ hu ?_⟩
  calc x * a * u = x * (a * u) := by ring
    _ = b * (x * r) := by rw [hr]; ring
    _ = b * t * u := by rw [ht]; ring

/-- **DCC on divisorial ideals containing `u`** in a Mori domain. -/
theorem wellFoundedLT_of_mem {u : R} (hu : u ≠ 0)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    WellFoundedLT {I : Ideal R // u ∈ I ∧ IsDivisorialIdeal I} := by
  let g : {I : Ideal R // u ∈ I ∧ IsDivisorialIdeal I} →
      {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I} := fun I =>
    ⟨ucol u I.val, fun h => hu (by
        have : u ∈ ucol u I.val := mem_ucol.mpr fun i _ => dvd_mul_left u i
        rwa [h, Ideal.mem_bot] at this),
      isDivisorialIdeal_iInf _ fun _ =>
        isDivisorialIdeal_colon (isDivisorialIdeal_span_singleton hu) _⟩
  have hanti : ∀ I J : {I : Ideal R // u ∈ I ∧ IsDivisorialIdeal I}, I < J → g J < g I := by
    intro I J hIJ
    have hle : I.val ≤ J.val := le_of_lt hIJ
    refine lt_of_le_of_ne (show ucol u J.val ≤ ucol u I.val from fun r hr =>
      mem_ucol.mpr fun i hi => mem_ucol.mp hr i (hle hi)) fun heq => ?_
    have heq' : ucol u J.val = ucol u I.val := congrArg Subtype.val heq
    apply ne_of_lt hIJ
    refine Subtype.ext (le_antisymm hle fun x hx => mem_of_forall_ucol hu I.property.2 I.property.1 ?_)
    intro r hr
    rw [← heq'] at hr
    exact (mem_ucol.mp hr) x hx
  exact Subrelation.wf (fun {I J} h => hanti I J h) (InvImage.wf g hwf)

/-- **Barucci, Theorem 3.3 (b) for `u`**: if `u ≠ 0` lies in every nonzero prime of a Mori
domain, there are finitely many maximal divisorial ideals. -/
theorem finite_isMaxDiv {u : R} (hu : u ≠ 0) (hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → u ∈ P)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    ∃ s : Finset (Ideal R), ∀ P, IsMaxDiv P ↔ P ∈ s := by
  classical
  have hT := wellFoundedLT_of_mem hu hwf
  have hgood : ∀ s : Finset (Ideal R), (∀ P ∈ s, IsMaxDiv P) →
      u ∈ s.inf id ∧ IsDivisorialIdeal (s.inf id) := fun s hs =>
    Finset.inf_induction (p := fun I : Ideal R => u ∈ I ∧ IsDivisorialIdeal I)
      ⟨Submodule.mem_top, isDivisorialIdeal_top⟩
      (fun _ h₁ _ h₂ => ⟨Ideal.mem_inf.mpr ⟨h₁.1, h₂.1⟩, isDivisorialIdeal_inf h₁.2 h₂.2⟩)
      fun P hPs => ⟨hP P (hs P hPs).isPrime (hs P hPs).1, (hs P hPs).2.2.1⟩
  obtain ⟨I₀, ⟨s₀, hs₀, hI₀⟩, hmin⟩ := hT.has_min
    {I : {I : Ideal R // u ∈ I ∧ IsDivisorialIdeal I} |
      ∃ s : Finset (Ideal R), (∀ P ∈ s, IsMaxDiv P) ∧ I.val = s.inf id}
    ⟨⟨⊤, Submodule.mem_top, isDivisorialIdeal_top⟩, ∅, by simp, by simp⟩
  refine ⟨s₀, fun P => ⟨fun hPm => ?_, hs₀ P⟩⟩
  have hs' : ∀ Q ∈ insert P s₀, IsMaxDiv Q := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact hPm
    · exact hs₀ Q hQ
  have hI₀P : I₀.val ≤ P := by
    by_contra hnot
    refine hmin ⟨(insert P s₀).inf id, hgood _ hs'⟩ ⟨insert P s₀, hs', rfl⟩ ?_
    change (insert P s₀).inf id < I₀.val
    rw [Finset.inf_insert, hI₀]
    refine lt_of_le_of_ne inf_le_right fun h => hnot ?_
    rw [hI₀, ← h]
    exact inf_le_left
  rw [hI₀] at hI₀P
  obtain ⟨Q, hQ, hQP⟩ := (hPm.isPrime.inf_le' (f := id)).mp hI₀P
  have := (hs₀ Q hQ).2.2.2 P hPm.2.2.1 hPm.2.1 hQP
  rw [this]
  exact hQ

/-- **Goldman ∧ Mori ⟹ finitely many maximal ideals.** -/
theorem finite_maximal {u : R} (hu : u ≠ 0) (hP : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → u ∈ P)
    (hwf : WellFoundedGT {I : Ideal R // I ≠ ⊥ ∧ IsDivisorialIdeal I}) :
    {I : Ideal R | I.IsMaximal}.Finite := by
  classical
  obtain ⟨s, hs⟩ := finite_isMaxDiv hu hP hwf
  refine ((insert ⊥ s : Finset (Ideal R)) : Set (Ideal R)).toFinite.subset fun m hm => ?_
  have hm : m.IsMaximal := hm
  by_cases hm0 : m = ⊥
  · simp [hm0]
  by_contra hms
  have hnot : ∀ P ∈ insert ⊥ s, ¬ m ≤ P := by
    intro P hP' hmP
    rcases Finset.mem_insert.mp hP' with rfl | hPs
    · exact hm0 (le_bot_iff.mp hmP)
    · have hPm := (hs P).mpr hPs
      have : m = P := hm.eq_of_le hPm.2.1 hmP
      exact hms (by simp [this, hPs])
  have hav := mt (Ideal.subset_union_prime (s := insert ⊥ s) (f := id) (I := m) ⊥ ⊥
    fun i hi hia _ => by
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact absurd rfl hia
      · exact ((hs i).mpr his).isPrime).mp (by
    rintro ⟨P, hP', hmP⟩
    exact hnot P hP' hmP)
  obtain ⟨a, ham, ha⟩ := Set.not_subset.mp hav
  simp only [Set.mem_iUnion, id, not_exists, Finset.coe_insert, Set.mem_insert_iff,
    Finset.mem_coe] at ha
  have ha0 : a ≠ 0 := fun h => ha ⊥ (Or.inl rfl) (h ▸ Submodule.zero_mem _)
  have hspan0 : Ideal.span {a} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hspantop : Ideal.span {a} ≠ ⊤ := fun h =>
    hm.ne_top (Ideal.eq_top_of_isUnit_mem _ ham (Ideal.span_singleton_eq_top.mp h))
  obtain ⟨P, hPm, haP⟩ := exists_isMaxDiv hwf hspan0 hspantop (isDivisorialIdeal_span_singleton ha0)
  exact ha P (Or.inr ((hs P).mp hPm)) (haP (Ideal.mem_span_singleton_self a))

end GoldmanMori

variable {R : Type u} [Ring R]

/-- **T_101045** (matching `T_101045/LOG.yaml`, `0:145 ∧ 0:122 ⟹ 0:24`): *a Goldman domain that is
a Mori domain is semilocal.* -/
@[dart_ring_theorem]
theorem T_101045 : P_145 R ∧ P_122 R → P_24 R := by
  rintro ⟨h145, ⟨hc, hd, hwf⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hd
  obtain ⟨u, hu, hdvd⟩ := exists_forall_dvd_pow_of_P_145 h145
  exact P_24_of_finite_maximal (GoldmanMori.finite_maximal hu
    (fun P hP hP0 => mem_of_isPrime_of_ne_bot_of_forall_dvd_pow hdvd hP hP0) hwf)

end DartLean
