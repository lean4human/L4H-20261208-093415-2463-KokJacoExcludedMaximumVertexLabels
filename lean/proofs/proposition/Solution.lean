-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet
import Mathlib.NumberTheory.Rayleigh

open D5.S3.ConceptDynamics.GraphColoring
open D5.S0.Certificates.JacoExponentialDominationRefutation (Adj endpointTable extendEndpoints jacoRight)
open D5.S3.ConceptDynamics.GraphColoring.JacoDomPathDiameterRefutation (jaco Vertex)
open D5.S3.ConceptDynamics.GraphColoring.JacoEndpointBeatty
open D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet (jaconian)

private theorem endpointTablesAgree (i : ℕ) :
    KokJacoExcluded.endpointTable i = endpointTable i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [KokJacoExcluded.endpointTable, endpointTable, ih]
      rfl

private theorem graphsAgree (n : ℕ) : KokJacoExcluded.graph n = jaco n := by
  ext v w
  change KokJacoExcluded.adjacent v.1 w.1 ↔ Adj v.1 w.1
  simp only [KokJacoExcluded.adjacent, Adj, KokJacoExcluded.rightEndpoint,
    jacoRight, endpointTablesAgree]

private theorem maximumLabelsAgree (n : ℕ) :
    KokJacoExcluded.maximumLabels n = jaconian n := by
  have labelsCongr (G H : SimpleGraph (Vertex n))
      [decG : DecidableRel G.Adj] [decH : DecidableRel H.Adj] (h : G = H) :
      ((Finset.univ.filter fun v => G.degree v = G.maxDegree).map
        (Function.Embedding.subtype _)) =
      ((Finset.univ.filter fun v => H.degree v = H.maxDegree).map
        (Function.Embedding.subtype _)) := by
    subst H
    have heq : decG = decH := Subsingleton.elim _ _
    cases heq
    rfl
  unfold KokJacoExcluded.maximumLabels jaconian
  exact labelsCongr _ _ (graphsAgree n)

private theorem maxAtRightEndpoint (i : ℕ) (hi : 1 ≤ i) :
    (jaco (jacoRight i)).maxDegree = i := by
  have hr := endpoint_eq_beatty i
  let v : Vertex (jacoRight i) := ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩⟩
  have hv := (jaco (jacoRight i)).degree_le_maxDegree v
  rw [JacoMaximumDegree.degree_formula] at hv
  change min i (jacoRight i - beattyOut i) ≤ (jaco (jacoRight i)).maxDegree at hv
  apply le_antisymm _ (by omega)
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro w
  rw [JacoMaximumDegree.degree_formula]
  by_cases h : w.1 ≤ i
  · exact (min_le_left _ _).trans h
  · have hb := JacoMaximumDegree.out_mono (by omega : i ≤ w.1)
    exact (min_le_right _ _).trans (by omega)

private theorem canBeUnique (i : ℕ) (hi : 2 ≤ i) :
    (∃ n : ℕ, i ≤ n ∧ jaconian n = {i}) ↔ beattyOut (i + 1) = beattyOut i + 1 := by
  obtain ⟨_, hinterval, hsingle, _⟩ := JacoMaximumSet.result
  constructor
  · rintro ⟨n, hin, h⟩
    have hn : 2 ≤ n := by omega
    have hset := (hinterval n hn).2.1
    have hp : (jaco n).maxDegree = i := by
      have hmem : i ∈ Finset.Icc (jaco n).maxDegree
          (jacoRight (n - (jaco n).maxDegree)) := by rw [← hset, h]; simp
      have hbounds := Finset.mem_Icc.mp hmem
      have hmin : (jaco n).maxDegree ∈ jaconian n := by
        rw [hset]
        exact Finset.mem_Icc.mpr ⟨le_rfl, hbounds.1.trans hbounds.2⟩
      simpa [h] using hmin
    have hs := ((hsingle n hn).2.1).mp (by simpa only [hp] using h)
    simpa only [hp] using hs.2
  · intro hb
    have hn : i ≤ jacoRight i := by rw [endpoint_eq_beatty]; omega
    have hp := maxAtRightEndpoint i (by omega)
    refine ⟨jacoRight i, hn, ?_⟩
    have hs := ((hsingle (jacoRight i) (by omega)).2.1).mpr
      ⟨by rw [hp], by rw [hp]; exact hb⟩
    simpa only [hp] using hs

private theorem castBeattyOut (i : ℕ) :
    (beattyOut i : ℤ) = ⌊((i : ℝ) + 1) / Real.goldenRatio⌋ := by
  unfold beattyOut
  exact Int.natCast_floor_eq_floor (by positivity)

private theorem lowerBeattyHit (i : ℕ) :
    (∃ t : ℤ, 0 < t ∧ beattySeq Real.goldenRatio t = (i : ℤ) + 1) ↔
      beattyOut i < beattyOut (i + 1) := by
  have hphi := Real.goldenRatio_pos
  have h := castBeattyOut i
  have hs : (beattyOut (i + 1) : ℤ) = ⌊((i : ℝ) + 2) / Real.goldenRatio⌋ := by
    rw [castBeattyOut]
    push_cast
    congr 2
    ring
  constructor
  · rintro ⟨t, ht, he⟩
    have hf := Int.floor_eq_iff.mp he
    push_cast at hf
    have hne := (Real.goldenRatio_irrational.intCast_mul ht.ne').ne_int ((i : ℤ) + 1)
    push_cast at hne
    have hl : (i : ℝ) + 1 < (t : ℝ) * Real.goldenRatio :=
      lt_of_le_of_ne hf.1 (Ne.symm hne)
    have h1 : (beattyOut i : ℤ) < t := by
      rw [h, Int.floor_lt, div_lt_iff₀ hphi]
      exact hl
    have h2 : t ≤ (beattyOut (i + 1) : ℤ) := by
      rw [hs, Int.le_floor, le_div_iff₀ hphi]
      linarith [hf.2]
    omega
  · intro hj
    let t : ℤ := beattyOut (i + 1)
    have ht : 0 < t := by dsimp [t]; omega
    refine ⟨t, ht, Int.floor_eq_iff.mpr ?_⟩
    have hl : ((i : ℝ) + 1) / Real.goldenRatio < t := by
      apply Int.floor_lt.mp
      rw [← h]
      dsimp [t]
      exact_mod_cast hj
    have hh : (t : ℝ) ≤ ((i : ℝ) + 2) / Real.goldenRatio := by
      exact (Int.le_floor.mp (by exact hs.le))
    have hne := (Real.goldenRatio_irrational.intCast_mul ht.ne').ne_int ((i : ℤ) + 2)
    push_cast at hne
    have hl' := (div_lt_iff₀ hphi).mp hl
    have hh' := lt_of_le_of_ne ((le_div_iff₀ hphi).mp hh) hne
    push_cast
    constructor <;> linarith

private theorem plateauIffUpperBeatty (i : ℕ) :
    beattyOut (i + 1) = beattyOut i ↔
      ∃ t : ℤ, 0 < t ∧ beattySeq (Real.goldenRatio ^ 2) t = (i : ℤ) + 1 := by
  have hconj : Real.goldenRatio.HolderConjugate (Real.goldenRatio ^ 2) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨Real.one_lt_goldenRatio, ?_⟩
    field_simp [Real.goldenRatio_pos.ne']
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have partition :=
    Irrational.beattySeq_symmDiff_beattySeq_pos hconj Real.goldenRatio_irrational
  have hm : (i : ℤ) + 1 ∈ symmDiff {beattySeq Real.goldenRatio t | t > 0}
      {beattySeq (Real.goldenRatio ^ 2) t | t > 0} := by
    rw [partition]
    exact (by omega : 0 < (i : ℤ) + 1)
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq] at hm
  have hmono : beattyOut i ≤ beattyOut (i + 1) := JacoMaximumDegree.out_mono (Nat.le_succ i)
  rcases hm with ⟨hl, hnu⟩ | ⟨hu, hnl⟩
  · have hj := (lowerBeattyHit i).mp hl
    exact ⟨fun he => (hj.ne he.symm).elim, fun he => (hnu he).elim⟩
  · exact ⟨fun _ => hu, fun _ => le_antisymm (le_of_not_gt ((lowerBeattyHit i).not.mp hnl)) hmono⟩

private theorem beattyOutStep (i : ℕ) : beattyOut (i + 1) ≤ beattyOut i + 1 := by
  have hphi := Real.one_lt_goldenRatio
  have h : (1 : ℝ) / Real.goldenRatio < 1 := (div_lt_one Real.goldenRatio_pos).mpr hphi
  have hi := Int.lt_floor_add_one (((i : ℝ) + 1) / Real.goldenRatio)
  have hs : ⌊(((i + 1 : ℕ) : ℝ) + 1) / Real.goldenRatio⌋ < (beattyOut i : ℤ) + 2 := by
    rw [Int.floor_lt]
    rw [← castBeattyOut] at hi
    push_cast at hi ⊢
    rw [add_div]
    linarith
  rw [← castBeattyOut] at hs
  omega

private theorem firstFloor : ⌊(1 : ℝ) * Real.goldenRatio ^ 2⌋ = 2 := by
  rw [Int.floor_eq_iff, one_mul, Real.goldenRatio_sq]
  constructor <;> norm_num <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

theorem wishpool_solution : wishpool_target_prop := by
  intro i hi
  simp only [maximumLabelsAgree]
  by_cases h1 : i = 1
  · subst i
    constructor
    · intro h
      exact (h 1 le_rfl JacoMaximumSet.result.1).elim
    · rintro ⟨t, ht, he⟩
      have hr : (2 : ℝ) ≤ t := by exact_mod_cast ht
      have hp : (2 : ℝ) < Real.goldenRatio ^ 2 := by
        rw [Real.goldenRatio_sq]
        linarith [Real.one_lt_goldenRatio]
      have hf : 4 ≤ ⌊(t : ℝ) * Real.goldenRatio ^ 2⌋ := by
        apply Int.le_floor.mpr
        push_cast
        nlinarith
      unfold KokJacoExcluded.sequenceValue at he
      omega
  · have hn : 2 ≤ i := by omega
    have hmono : beattyOut i ≤ beattyOut (i + 1) := JacoMaximumDegree.out_mono (Nat.le_succ i)
    have hstep := beattyOutStep i
    calc
      (∀ n, i ≤ n → jaconian n ≠ {i}) ↔ ¬ ∃ n, i ≤ n ∧ jaconian n = {i} := by
        simp only [not_exists, not_and]
      _ ↔ beattyOut (i + 1) = beattyOut i := by
        rw [canBeUnique i hn]
        omega
      _ ↔ ∃ t : ℤ, 0 < t ∧ beattySeq (Real.goldenRatio ^ 2) t = (i : ℤ) + 1 :=
        plateauIffUpperBeatty i
      _ ↔ ∃ t : ℕ, 2 ≤ t ∧ (i : ℤ) = KokJacoExcluded.sequenceValue t := by
        unfold KokJacoExcluded.sequenceValue beattySeq
        constructor
        · rintro ⟨t, ht, he⟩
          have h2 : 2 ≤ t := by
            by_contra hc
            have ht1 : t = 1 := by omega
            rw [ht1, Int.cast_one, firstFloor] at he
            omega
          refine ⟨t.toNat, by omega, ?_⟩
          have hc : (t.toNat : ℝ) = (t : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg ht.le)
          rw [hc]
          omega
        · rintro ⟨t, ht, he⟩
          refine ⟨t, by omega, ?_⟩
          push_cast
          omega
