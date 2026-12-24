module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, "A Simple Construction of
   Tournaments with Finite and Uncountable Dichromatic Number", arXiv:2401.00829,
   https://arxiv.org/abs/2401.00829v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InfiniteColoring
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Uncountable Tournaments with Uncountable Dichromatic Number

This module formalizes Section 2.4 of Arpan Sadhukhan, *"A Simple Construction of Tournaments with
Finite and Uncountable Dichromatic Number"* (`arXiv:2401.00829`), constructing the tournament
`uncountableTournament` (`T⃗_{ℵ₁}`) on `ℝ × ℝ` and proving:

- `uncountableTournament`, `isTournament_uncountableTournament`: the tournament on `ℝ × ℝ`
  directing same-second-coordinate pairs forward in `toLex` and different-second-coordinate pairs
  backward in `toLex`.
- `countable_of_pairwise_disjoint_isOpen_nonempty`,
  `countable_of_pairwise_disjoint_ereal_interval`: there do not exist uncountably many pairwise
  disjoint nonempty open subsets or open intervals of `ℝ`.
- `not_exists_nat_acyclicColoring_uncountableTournament`,
  `aleph_one_le_cardinalDichromaticNumber_uncountableTournament`: unconditionally in Lean with
  standard axioms (without assuming the Continuum Hypothesis), `uncountableTournament` admits no
  acyclic `ℕ`-coloring (`ℵ₀`-acyclic coloring) and therefore has uncountable cardinal dichromatic
  number `ℵ₁ ≤ uncountableTournament.cardinalDichromaticNumber`.
- `mk_uncountableTournament_of_ch`, `cardinalDichromaticNumber_uncountableTournament_of_ch`:
  assuming `Cardinal.ContinuumHypothesis`, `#(ℝ × ℝ) = ℵ₁` and
  `uncountableTournament.cardinalDichromaticNumber = ℵ₁`.

## Source correspondence

- `Tournaments_with_fixed_dichromatic_number.tex`
  (`arXiv:2401.00829`), Section 2.4:
  - Construction of `T⃗_{ℵ₁}`: `uncountableTournament`, `isTournament_uncountableTournament`.
  - `\label{Interval}`: `countable_of_pairwise_disjoint_isOpen_nonempty`,
    `countable_of_pairwise_disjoint_ereal_interval`.
  - `\label{disjoint}` (pairwise disjointness of the intervals `(m_r, M_r)`): proved inside
    `not_exists_nat_acyclicColoring_uncountableTournament`.
  - Main theorem of Section 2.4: `not_exists_nat_acyclicColoring_uncountableTournament`,
    `aleph_one_le_cardinalDichromaticNumber_uncountableTournament`,
    `mk_uncountableTournament_of_ch`, `cardinalDichromaticNumber_uncountableTournament_of_ch`.

## Formalization Notes

The original Section 2.4 uses the Continuum Hypothesis to identify the real plane with a set
of cardinality $\aleph_1$. The same interval argument applies to the restriction
to any
uncountable subset of the reals in both coordinates. Choosing such a subset of cardinality
$\aleph_1$ yields the exact cardinality and dichromatic number unconditionally; see
`exists_aleph_one_tournament`. This is an extension of the original result, not a claim
that the source theorem is false.
-/

@[expose] public section

open Cardinal Function

namespace Papers.arxiv_2401_00829

section UncountableTournament

/-- The uncountable tournament `T⃗_{ℵ₁}` on `ℝ × ℝ`: pairs on the same horizontal line
(`p.2 = q.2`) are directed forward (`toLex p < toLex q`), while pairs on distinct horizontal
lines (`p.2 ≠ q.2`) are directed backward (`toLex q < toLex p`). -/
def uncountableTournament : Digraph (ℝ × ℝ) where
  Adj p q := (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)

/-- Definitional unfolding of `uncountableTournament`. -/
lemma uncountableTournament_def :
    uncountableTournament =
      ⟨fun p q ↦ (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)⟩ := rfl

@[simp, grind =] theorem uncountableTournament_adj (p q : ℝ × ℝ) :
    uncountableTournament.Adj p q ↔
      (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p) := .rfl

/-- `uncountableTournament` is a tournament on `ℝ × ℝ`. -/
theorem isTournament_uncountableTournament : uncountableTournament.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun p hp ↦ hp.elim (fun h ↦ lt_irrefl _ h.2) (fun h ↦ lt_irrefl _ h.2), ?_⟩
  intro p q hne
  have hlex : toLex p ≠ toLex q := fun h ↦ hne (ofLex.injective h)
  rcases lt_or_gt_of_ne hlex with hlt | hgt <;> by_cases hc : p.2 = q.2
  · simp [hlt, hlt.not_gt, hc]
  · simp [hlt, hlt.not_gt, hc, Ne.symm hc]
  · simp [hgt, hgt.not_gt, hc]
  · simp [hgt, hgt.not_gt, hc, Ne.symm hc]

/-- Openness of extended real open intervals `{x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}`. -/
private lemma isOpen_ereal_interval (a b : EReal) :
    IsOpen {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b} := by
  have ha : IsOpen {x : ℝ | a < (x : EReal)} := by
    induction a using EReal.rec with
    | bot =>
      have : {x : ℝ | (⊥ : EReal) < (x : EReal)} = Set.univ := by
        ext x; simp [EReal.bot_lt_coe]
      rw [this]; exact isOpen_univ
    | coe r =>
      have : {x : ℝ | (r : EReal) < (x : EReal)} = Set.Ioi r := by
        ext x; exact EReal.coe_lt_coe_iff
      rw [this]; exact isOpen_Ioi
    | top =>
      have : {x : ℝ | (⊤ : EReal) < (x : EReal)} = ∅ := by
        ext x; simp [not_top_lt]
      rw [this]; exact isOpen_empty
  have hb : IsOpen {x : ℝ | (x : EReal) < b} := by
    induction b using EReal.rec with
    | bot =>
      have : {x : ℝ | (x : EReal) < (⊥ : EReal)} = ∅ := by
        ext x; simp [not_lt_bot]
      rw [this]; exact isOpen_empty
    | coe r =>
      have : {x : ℝ | (x : EReal) < (r : EReal)} = Set.Iio r := by
        ext x; exact EReal.coe_lt_coe_iff
      rw [this]; exact isOpen_Iio
    | top =>
      have : {x : ℝ | (x : EReal) < (⊤ : EReal)} = Set.univ := by
        ext x; simp [EReal.coe_lt_top]
      rw [this]; exact isOpen_univ
  exact ha.inter hb

/-- Any pairwise disjoint collection of nonempty open subsets of `ℝ` indexed on a set `S : Set ι`
is countable. -/
theorem countable_of_pairwise_disjoint_isOpen_nonempty {ι : Type*} {S : Set ι} (f : ι → Set ℝ)
    (hdisj : S.PairwiseDisjoint f) (hopen : ∀ i ∈ S, IsOpen (f i))
    (hne : ∀ i ∈ S, (f i).Nonempty) : S.Countable :=
  hdisj.countable_of_isOpen hopen hne

/-- Any pairwise disjoint family of nonempty open intervals
`{x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i}` indexed by `S : Set ι` is countable. -/
theorem countable_of_pairwise_disjoint_ereal_interval {ι : Type*} {S : Set ι} (a b : ι → EReal)
    (hdisj : S.PairwiseDisjoint fun i ↦ {x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i})
    (hne : ∀ i ∈ S, {x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i}.Nonempty) :
    S.Countable :=
  countable_of_pairwise_disjoint_isOpen_nonempty
    (fun i ↦ {x : ℝ | a i < (x : EReal) ∧ (x : EReal) < b i}) hdisj
    (fun i _ ↦ isOpen_ereal_interval (a i) (b i)) hne

private lemma not_countable_univ_real : ¬ (Set.univ : Set ℝ).Countable := by
  intro h
  have hle : #(Set.univ : Set ℝ) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr h
  rw [Cardinal.mk_univ, Cardinal.mk_real] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- If both coordinate sets are uncountable, a countable coloring cannot avoid
the monochromatic triples with two outer points on one horizontal line and
the middle point on another. -/
private theorem exists_monochromatic_grid_triple (A B : Set ℝ)
    (hA : ¬ A.Countable) (hB : ¬ B.Countable)
    (c : ℝ × B → ℕ) :
    ∃ (r r' : B) (x₁ x₂ x₃ : ℝ),
      r ≠ r' ∧ x₁ ∈ A ∧ x₂ ∈ A ∧ x₃ ∈ A ∧
      x₁ < x₂ ∧ x₂ < x₃ ∧ c (x₁, r) = c (x₂, r') ∧ c (x₂, r') = c (x₃, r) := by
  classical
  by_contra! habs
  have hf_exists : ∀ r : B,
      ∃ j : ℕ, ∃ x₁ x₂ x₃ : ℝ, x₁ ∈ A ∧ x₂ ∈ A ∧ x₃ ∈ A ∧
        x₁ < x₂ ∧ x₂ < x₃ ∧ c (x₁, r) = j ∧ c (x₂, r) = j ∧ c (x₃, r) = j := by
    intro r
    have : Uncountable A := by
      exact not_countable_iff.mp (by simpa using hA)
    have hmk : #(ℕ) < #A := by
      rw [Cardinal.mk_nat]
      exact Cardinal.aleph0_lt_mk_iff.mpr inferInstance
    obtain ⟨j, hj⟩ := Cardinal.exists_uncountable_fiber (fun x : A ↦ c (x, r)) hmk
    let T : Set A := (fun x : A ↦ c (x, r)) ⁻¹' {j}
    have hTc : ¬ T.Countable := by
      intro hh
      have : Countable T := hh
      exact (not_countable_iff.mpr hj) inferInstance
    have hTinf : T.Infinite := fun hf ↦ hTc hf.countable
    obtain ⟨a, ha⟩ := hTinf.nonempty
    obtain ⟨b, hb, hba⟩ := (hTinf.sdiff (Set.finite_singleton a)).nonempty
    obtain ⟨d, hd, hda⟩ := (hTinf.sdiff ((Set.finite_singleton b).insert a)).nonempty
    have ha' : c (a, r) = j := ha
    have hb' : c (b, r) = j := hb
    have hd' : c (d, r) = j := hd
    have hba' : b ≠ a := hba
    have hda' : d ≠ a := fun h ↦ hda (by simp [h])
    have hdb' : d ≠ b := fun h ↦ hda (by simp [h])
    have h₁ : (a:ℝ) ≠ b := fun h ↦ hba' (Subtype.ext h.symm)
    have h₂ : (a:ℝ) ≠ d := fun h ↦ hda' (Subtype.ext h.symm)
    have h₃ : (b:ℝ) ≠ d := fun h ↦ hdb' (Subtype.ext h.symm)
    rcases lt_or_gt_of_ne h₁ with hab | hba <;>
      rcases lt_or_gt_of_ne h₂ with had | hda <;>
      rcases lt_or_gt_of_ne h₃ with hbd | hdb
    all_goals first
      | exact ⟨j, a, b, d, a.property, b.property, d.property, hab, hbd, ha', hb', hd'⟩
      | exact ⟨j, a, d, b, a.property, d.property, b.property, had, hdb, ha', hd', hb'⟩
      | exact ⟨j, b, a, d, b.property, a.property, d.property, hba, had, hb', ha', hd'⟩
      | exact ⟨j, b, d, a, b.property, d.property, a.property, hbd, hda, hb', hd', ha'⟩
      | exact ⟨j, d, a, b, d.property, a.property, b.property, hda, hab, hd', ha', hb'⟩
      | exact ⟨j, d, b, a, d.property, b.property, a.property, hdb, hba, hd', hb', ha'⟩
  let f : B → ℕ := fun r ↦ Nat.find (hf_exists r)
  have hf_spec : ∀ r : B, ∃ x₁ x₂ x₃ : ℝ, x₁ ∈ A ∧ x₂ ∈ A ∧ x₃ ∈ A ∧
    x₁ < x₂ ∧ x₂ < x₃ ∧ c (x₁, r) = f r ∧ c (x₂, r) = f r ∧ c (x₃, r) = f r :=
    fun r ↦ Nat.find_spec (hf_exists r)
  have : Uncountable B := not_countable_iff.mp (by simpa using hB)
  have hmk : #(ℕ) < #B := by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_lt_mk_iff.mpr inferInstance
  obtain ⟨i₀, hi₀⟩ := Cardinal.exists_uncountable_fiber f hmk
  let S : Set B := {r : B | f r = i₀}
  have hS_unc : ¬ S.Countable := by
    intro hh
    have : Countable S := hh
    exact (not_countable_iff.mpr hi₀) (show Countable (f ⁻¹' {i₀}) from hh)
  let X : B → Set ℝ := fun r ↦ {x : ℝ | x ∈ A ∧ c (x, r) = i₀}
  let m : B → EReal := fun r ↦ sInf ((fun x : ℝ ↦ (x : EReal)) '' X r)
  let M : B → EReal := fun r ↦ sSup ((fun x : ℝ ↦ (x : EReal)) '' X r)
  let I : B → Set ℝ := fun r ↦ {x : ℝ | m r < (x : EReal) ∧ (x : EReal) < M r}
  have h_mid : ∀ r ∈ S, ∃ x : ℝ, x ∈ X r ∧ x ∈ I r := by
    intro r hr
    have hfr : f r = i₀ := hr
    obtain ⟨x₁, x₂, x₃, ha1, ha2, ha3, h12, h23, hc1, hc2, hc3⟩ := hf_spec r
    rw [hfr] at hc1 hc2 hc3
    refine ⟨x₂, ⟨ha2, hc2⟩, ?_, ?_⟩
    · exact lt_of_le_of_lt (sInf_le ⟨x₁, ⟨ha1, hc1⟩, rfl⟩) (EReal.coe_lt_coe h12)
    · exact lt_of_lt_of_le (EReal.coe_lt_coe h23) (le_sSup ⟨x₃, ⟨ha3, hc3⟩, rfl⟩)
  have hne : ∀ r ∈ S, (I r).Nonempty := fun r hr ↦
    let ⟨x, _, hxI⟩ := h_mid r hr; ⟨x, hxI⟩
  have hno_cross : ∀ {r r' : B}, r ≠ r' → ∀ {x' : ℝ}, x' ∈ X r' → x' ∉ I r := by
    intro r r' hne_rr' x' hx' hx'I
    obtain ⟨hm_lt, hlt_M⟩ := hx'I
    obtain ⟨y₁, ⟨x₁, hx₁, rfl⟩, h1⟩ := sInf_lt_iff.mp hm_lt
    obtain ⟨y₂, ⟨x₂, hx₂, rfl⟩, h2⟩ := lt_sSup_iff.mp hlt_M
    rw [EReal.coe_lt_coe_iff] at h1 h2
    exact habs r r' x₁ x' x₂ hne_rr' hx₁.1 hx'.1 hx₂.1 h1 h2
      (hx₁.2.trans hx'.2.symm) (hx'.2.trans hx₂.2.symm)
  have hdisj : S.PairwiseDisjoint I := by
    intro r hr r' hr' hne_rr'
    rw [Function.onFun, Set.disjoint_left]
    intro x₀ hx₀r hx₀r'
    have hsplit : ∀ y ∈ X r', (y : EReal) ≤ m r ∨ M r ≤ (y : EReal) := by
      intro y hy
      by_contra hnot
      push Not at hnot
      exact hno_cross hne_rr' hy hnot
    by_cases hleft : ∀ y ∈ X r', (y : EReal) ≤ m r
    · have hM' : M r' ≤ m r := sSup_le fun z ⟨y, hy, hz⟩ ↦ hz ▸ hleft y hy
      exact lt_irrefl _ ((hx₀r.1.trans hx₀r'.2).trans_le hM')
    · by_cases hright : ∀ y ∈ X r', M r ≤ (y : EReal)
      · have hm' : M r ≤ m r' := le_sInf fun z ⟨y, hy, hz⟩ ↦ hz ▸ hright y hy
        exact lt_irrefl _ ((hx₀r'.1.trans hx₀r.2).trans_le hm')
      · push Not at hleft hright
        obtain ⟨y₁, hy₁, hy₁_gt⟩ := hleft
        obtain ⟨y₂, hy₂, hy₂_lt⟩ := hright
        have hy₁_ge : M r ≤ (y₁ : EReal) := (hsplit y₁ hy₁).resolve_left hy₁_gt.not_ge
        have hy₂_le : (y₂ : EReal) ≤ m r := (hsplit y₂ hy₂).resolve_right hy₂_lt.not_ge
        have hm' : m r' ≤ m r := (sInf_le (Set.mem_image_of_mem _ hy₂)).trans hy₂_le
        have hM' : M r ≤ M r' := hy₁_ge.trans (le_sSup (Set.mem_image_of_mem _ hy₁))
        obtain ⟨xmid, hxmidX, hxmidI⟩ := h_mid r hr
        exact hno_cross hne_rr'.symm hxmidX ⟨hm'.trans_lt hxmidI.1, hxmidI.2.trans_le hM'⟩
  exact hS_unc (countable_of_pairwise_disjoint_ereal_interval m M hdisj hne)


/-- The original grid adjacency rule on a square of real subtypes. -/
def gridAdj {S : Set ℝ} (p q : S × S) : Prop :=
  (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)

private theorem gridAdj_tournament {S : Set ℝ} :
    (∀ p : S × S, ¬ gridAdj p p) ∧
      ∀ p q : S × S, p ≠ q → (gridAdj p q ↔ ¬ gridAdj q p) := by
  refine ⟨fun p hp ↦ hp.elim (fun h ↦ lt_irrefl _ h.2) (fun h ↦ lt_irrefl _ h.2), ?_⟩
  intro p q hne
  have hlex : toLex p ≠ toLex q := fun h ↦ hne (ofLex.injective h)
  rcases lt_or_gt_of_ne hlex with hlt | hgt <;> by_cases hc : p.2 = q.2
  · simp [gridAdj, hlt, hlt.not_gt, hc]
  · simp [gridAdj, hlt, hlt.not_gt, hc, Ne.symm hc]
  · simp [gridAdj, hgt, hgt.not_gt, hc]
  · simp [gridAdj, hgt, hgt.not_gt, hc, Ne.symm hc]

private theorem grid_mono_cycle (S : Set ℝ) (hS : ¬ S.Countable) (c : S × S → ℕ) :
    ∃ a b d : S × S, c a = c b ∧ c b = c d ∧ gridAdj a b ∧ gridAdj b d ∧ gridAdj d a := by
  classical
  let cc : ℝ × S → ℕ := fun z ↦ if h : z.1 ∈ S then c (⟨z.1, h⟩, z.2) else 0
  obtain ⟨r, r', x₁, x₂, x₃, hr, h₁, h₂, h₃, h12, h23, hc12, hc23⟩ :=
    exists_monochromatic_grid_triple S S hS hS cc
  have H12 : c (⟨x₁, h₁⟩, r) = c (⟨x₂, h₂⟩, r') := by simpa [cc, h₁, h₂] using hc12
  have H23 : c (⟨x₂, h₂⟩, r') = c (⟨x₃, h₃⟩, r) := by simpa [cc, h₂, h₃] using hc23
  refine ⟨(⟨x₁, h₁⟩, r),(⟨x₃, h₃⟩, r),(⟨x₂, h₂⟩, r'), H12.trans H23, H23.symm, ?_, ?_, ?_⟩
  · exact .inl ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl (h12.trans h23))⟩
  · exact .inr ⟨hr, Prod.Lex.toLex_lt_toLex.mpr (.inl h23)⟩
  · exact .inr ⟨hr.symm, Prod.Lex.toLex_lt_toLex.mpr (.inl h12)⟩

/-- The restriction of the grid tournament to a square on a subset of the real line. -/
def gridTournament (S : Set ℝ) : Digraph (S × S) where
  Adj := gridAdj

/-- On the restricted carrier the edges agree exactly with the original real-plane tournament. -/
theorem gridTournament_adj_iff (S : Set ℝ) (p q : S × S) :
    (gridTournament S).Adj p q ↔
      uncountableTournament.Adj (p.1.val, p.2.val) (q.1.val, q.2.val) := by
  simp [gridTournament, gridAdj, Prod.Lex.lt_iff, Subtype.ext_iff]

theorem gridTournament_isTournament (S : Set ℝ) : (gridTournament S).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  exact ⟨gridAdj_tournament.1, gridAdj_tournament.2⟩

theorem gridTournament_not_exists_nat (S : Set ℝ) (hS : ¬ S.Countable) :
    ¬ ∃ c : S × S → ℕ, (gridTournament S).IsAcyclicColoring c := by
  rintro ⟨c, hc⟩
  obtain ⟨a, b, d, hab, hbd, ha, hb, hd⟩ := grid_mono_cycle S hS c
  exact ((gridTournament_isTournament S).isOriented.isTriangleFreeColoring_iff_forall_not_adj.mp
    hc.isTriangleFreeColoring) (c b) a b d hab rfl hbd.symm ⟨ha, hb, hd⟩

/-- Sadhukhan’s grid construction yields an $\aleph_1$-vertex tournament with
dichromatic number $\aleph_1$ without assuming the Continuum Hypothesis, by restricting
both coordinate sets to cardinality $\aleph_1$. This is an extension of Section 2.4. -/
theorem exists_aleph_one_tournament :
    ∃ S : Set ℝ, #(S × S) = (ℵ₁ : Cardinal.{0}) ∧
      (gridTournament S).IsTournament ∧
      (gridTournament S).cardinalDichromaticNumber = (ℵ₁ : Cardinal.{0}) := by
  have hle : (ℵ₁ : Cardinal.{0}) ≤ #ℝ := by
    rw [Cardinal.mk_real, Cardinal.aleph_one_le_iff]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨S, hS⟩ := Cardinal.le_mk_iff_exists_set.mp hle
  have hunc : ¬ S.Countable := by
    intro hc
    have h := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [hS] at h
    exact Cardinal.aleph0_lt_aleph_one.not_ge h
  have hcard : #(S × S) = (ℵ₁ : Cardinal.{0}) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hS]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
  have ht := gridTournament_isTournament S
  refine ⟨S, hcard, ht, le_antisymm ?_ ?_⟩
  · exact ht.isLoopless.cardinalDichromaticNumber_le_mk.trans_eq hcard
  · exact ht.isLoopless.aleph_one_le_cardinalDichromaticNumber_of_not_exists_nat
      (gridTournament_not_exists_nat S hunc)

/-- The full real-plane tournament has no countable acyclic coloring. -/
theorem not_exists_nat_acyclicColoring_uncountableTournament :
    ¬ ∃ c : (ℝ × ℝ) → ℕ, uncountableTournament.IsAcyclicColoring c := by
  rintro ⟨c, hc⟩
  obtain ⟨r, r', x₁, x₂, x₃, hr, _, _, _, h12, h23, hc12, hc23⟩ :=
    exists_monochromatic_grid_triple Set.univ Set.univ not_countable_univ_real
      not_countable_univ_real (fun p ↦ c (p.1, p.2.val))
  have hr' : r.val ≠ r'.val := fun h ↦ hr (Subtype.ext h)
  have ha : uncountableTournament.Adj (x₁, r.val) (x₃, r.val) :=
    .inl ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl (h12.trans h23))⟩
  have hb : uncountableTournament.Adj (x₃, r.val) (x₂, r'.val) :=
    .inr ⟨hr', Prod.Lex.toLex_lt_toLex.mpr (.inl h23)⟩
  have hd : uncountableTournament.Adj (x₂, r'.val) (x₁, r.val) :=
    .inr ⟨hr'.symm, Prod.Lex.toLex_lt_toLex.mpr (.inl h12)⟩
  exact (isTournament_uncountableTournament.isOriented.isTriangleFreeColoring_iff_forall_not_adj.mp
    hc.isTriangleFreeColoring) (c (x₂, r'.val)) (x₁, r.val) (x₃, r.val) (x₂, r'.val)
      hc12 hc23.symm rfl ⟨ha, hb, hd⟩

/-- **Uncountable cardinal dichromatic bound**: `uncountableTournament` has uncountable cardinal
dichromatic number, i.e., `ℵ₁ ≤ uncountableTournament.cardinalDichromaticNumber`, proved under
standard Lean axioms without assuming the Continuum Hypothesis. -/
theorem aleph_one_le_cardinalDichromaticNumber_uncountableTournament :
    (ℵ₁ : Cardinal.{0}) ≤ uncountableTournament.cardinalDichromaticNumber :=
  Digraph.IsLoopless.aleph_one_le_cardinalDichromaticNumber_of_not_exists_nat
    isTournament_uncountableTournament.isLoopless
    not_exists_nat_acyclicColoring_uncountableTournament

/-- Under `Cardinal.ContinuumHypothesis`, the vertex set `ℝ × ℝ` of `uncountableTournament` has
cardinality `ℵ₁`. -/
theorem mk_uncountableTournament_of_ch (hch : Cardinal.ContinuumHypothesis) :
    #(ℝ × ℝ) = (ℵ₁ : Cardinal.{0}) := by
  have hch' : (𝔠 : Cardinal.{0}) = ℵ₁ :=
    Cardinal.continuumHypothesis_iff.mp hch
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real, hch']
  exact Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)

/-- **Cardinal dichromatic equality under CH**: assuming `Cardinal.ContinuumHypothesis`,
`uncountableTournament` is a tournament on `ℵ₁` vertices with cardinal dichromatic number equal
to `ℵ₁`. -/
theorem cardinalDichromaticNumber_uncountableTournament_of_ch
    (hch : Cardinal.ContinuumHypothesis) :
    uncountableTournament.cardinalDichromaticNumber = (ℵ₁ : Cardinal.{0}) := by
  refine le_antisymm ?_ aleph_one_le_cardinalDichromaticNumber_uncountableTournament
  calc
    uncountableTournament.cardinalDichromaticNumber
      ≤ #(ℝ × ℝ) := isTournament_uncountableTournament.isLoopless.cardinalDichromaticNumber_le_mk
    _ = ℵ₁ := mk_uncountableTournament_of_ch hch

end UncountableTournament

end Papers.arxiv_2401_00829
