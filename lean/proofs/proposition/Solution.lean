import Target

private def cycRates (a b : Fin 9) : ℝ :=
  if b = a + 1 ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1 else 0

private def cycPins : Fin 2 → Fin 9 × Fin 9 :=
  fun i => if i = 0 then (0, 2) else (2, 0)

private lemma cycRates_nonneg (a b : Fin 9) : 0 ≤ cycRates a b := by
  unfold cycRates; split_ifs <;> norm_num

private lemma cycRates_del_irred :
    let del : Fin 9 → Fin 9 → ℝ :=
      fun a b => if ∃ i : Fin 2, cycPins i = (a, b) ∨ cycPins i = (b, a) then 0 else cycRates a b
    ∀ a b : Fin 9, Relation.ReflTransGen (fun u v => 0 < del u v) a b := by
  intro del a b
  have hstep : ∀ u : Fin 9, 0 < del u (u + 1) := by
    intro u
    have hnot : ¬ (∃ i : Fin 2, cycPins i = (u, u + 1) ∨ cycPins i = (u + 1, u)) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> fin_cases u <;> simp [cycPins] at hi
    dsimp only [del, cycRates]
    simp [hnot]
  have hwalk : ∀ (k : ℕ) (u : Fin 9), Relation.ReflTransGen (fun x y => 0 < del x y) u ((fun x : Fin 9 => x + 1)^[k] u) := by
    intro k
    induction k with
    | zero => intro u; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply']
      exact Relation.ReflTransGen.tail (ih u) (hstep _)
  have hiter : ∀ (k : ℕ) (u : Fin 9), ((fun x : Fin 9 => x + 1)^[k] u).val = (u.val + k) % 9 := by
    intro k; induction k with
    | zero => intro u; simp [Nat.mod_eq_of_lt u.isLt]
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply', Fin.val_add, ih u]
      simp [Nat.add_assoc]
  have hreach : (fun x : Fin 9 => x + 1)^[(b.val + 9 - a.val) % 9] a = b := by
    apply Fin.ext
    rw [hiter]
    have ha := a.isLt; have hb := b.isLt
    omega
  rw [← hreach]
  exact hwalk ((b.val + 9 - a.val) % 9) a

private lemma cycRates_irred :
    ∀ a b : Fin 9, Relation.ReflTransGen (fun u v => 0 < cycRates u v) a b := by
  intro a b
  induction cycRates_del_irred a b with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    refine Relation.ReflTransGen.tail ih ?_
    by_cases h : ∃ i : Fin 2, cycPins i = (u, v) ∨ cycPins i = (v, u)
    · simp [h] at huv
    · simpa [h] using huv

private lemma cycPins_valid :
    ∀ i : Fin 2, (cycPins i).1 ≠ (cycPins i).2 ∧
      0 < cycRates (cycPins i).1 (cycPins i).2 ∧ 0 < cycRates (cycPins i).2 (cycPins i).1 := by
  intro i
  fin_cases i <;> simp [cycPins, cycRates]

private lemma cycPins_sym2_inj :
    Function.Injective (fun i : Fin 2 => Sym2.mk (cycPins i)) := by
  intro i j hij
  have hev : Sym2.mk (cycPins i) (0, 2) = Sym2.mk (cycPins j) (0, 2) := congr_fun hij (0, 2)
  fin_cases i <;> fin_cases j
  · rfl
  · simp [cycPins] at hev
  · simp [cycPins] at hev
  · rfl


private def cycIsTree (root : Fin 9) (parent : Fin 9 → Fin 9) : Prop :=
  parent root = root ∧ (∀ v, v ≠ root → 0 < cycRates v (parent v)) ∧ ∀ v, ∃ k, parent^[k] v = root

private def cycContains (root : Fin 9) (parent : Fin 9 → Fin 9) (u v : Fin 9) : Prop :=
  u ≠ root ∧ parent u = v

private def cycHasStatus (root : Fin 9) (parent : Fin 9 → Fin 9) (i : Fin 2) (status : Option Bool) : Prop :=
  let forward := cycContains root parent (cycPins i).1 (cycPins i).2
  let backward := cycContains root parent (cycPins i).2 (cycPins i).1
  match status with
  | none => ¬ forward ∧ ¬ backward
  | some true => forward ∧ ¬ backward
  | some false => backward ∧ ¬ forward

private noncomputable def cycFilter (root : Fin 9) (status : Fin 2 → Option Bool) : Finset (Fin 9 → Fin 9) :=
  @Finset.filter (Fin 9 → Fin 9)
    (fun parent => cycIsTree root parent ∧ ∀ i, cycHasStatus root parent i (status i))
    (Classical.decPred _) Finset.univ

private noncomputable def cycTau (root : Fin 9) (status : Fin 2 → Option Bool) : ℝ :=
  ∑ parent ∈ cycFilter root status, ∏ v ∈ Finset.univ.erase root, cycRates v (parent v)

private def cycVA (st : Fin 2 → Option Bool) : ℝ :=
  if (st 0 = none ∧ st 1 = none) ∨ (st 0 = some false ∧ st 1 = some true) then 1 else 0

private def cycVB (st : Fin 2 → Option Bool) : ℝ :=
  if (st 0 = none ∧ st 1 = none) ∨ (st 0 = some true ∧ st 1 = some false) then 1 else 0

private lemma cycProd_one (root : Fin 9) (parent : Fin 9 → Fin 9) (ht : cycIsTree root parent) :
    ∏ v ∈ Finset.univ.erase root, cycRates v (parent v) = 1 := by
  refine Finset.prod_eq_one (fun v hv => ?_)
  have hpos := ht.2.1 v (Finset.ne_of_mem_erase hv)
  unfold cycRates at hpos ⊢
  split_ifs at hpos ⊢
  · rfl
  · linarith

private lemma cycEdge (root : Fin 9) (parent : Fin 9 → Fin 9) (v : Fin 9)
    (ht : cycIsTree root parent) (hv : v ≠ root) :
    parent v = v + 1 ∨ (v = 0 ∧ parent v = 2) ∨ (v = 2 ∧ parent v = 0) := by
  have hpos := ht.2.1 v hv
  unfold cycRates at hpos
  split_ifs at hpos with h
  · exact h
  · linarith

private lemma cycSt_swap (root : Fin 9) (parent : Fin 9 → Fin 9) (st : Fin 2 → Option Bool)
    (hst : ∀ i, cycHasStatus root parent i (st i)) :
    (st 0 = none ∧ st 1 = none) ∨ (st 0 = some true ∧ st 1 = some false) ∨ (st 0 = some false ∧ st 1 = some true) := by
  have h0 := hst 0
  have h1 := hst 1
  dsimp only [cycHasStatus, cycPins] at h0 h1
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
  cases hs0 : st 0 with
  | none =>
    rw [hs0] at h0
    cases hs1 : st 1 with
    | none => left; exact ⟨rfl, rfl⟩
    | some b => rw [hs1] at h1; cases b <;> [exact absurd h1.1 h0.1; exact absurd h1.1 h0.2]
  | some b0 =>
    rw [hs0] at h0
    cases b0 with
    | true =>
      cases hs1 : st 1 with
      | none => rw [hs1] at h1; exact absurd h0.1 h1.2
      | some b1 => rw [hs1] at h1; cases b1 with
        | true => exact absurd h1.1 h0.2
        | false => right; left; exact ⟨rfl, rfl⟩
    | false =>
      cases hs1 : st 1 with
      | none => rw [hs1] at h1; exact absurd h0.1 h1.1
      | some b1 => rw [hs1] at h1; cases b1 with
        | true => right; right; exact ⟨rfl, rfl⟩
        | false => exact absurd h1.1 h0.2

private lemma cycTree_std (root : Fin 9) : cycIsTree root (fun v => if v = root then root else v + 1) := by
  refine ⟨by simp, fun v hv => by simp [hv, cycRates], fun v => ?_⟩
  fin_cases root <;> fin_cases v <;> first
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
    | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩

private lemma cycTau_A (root : Fin 9) (hr01 : root = 0 ∨ root = 1) : cycTau root = cycVA := by
  classical
  funext st
  dsimp only [cycTau, cycVA]
  by_cases h00 : st 0 = none ∧ st 1 = none
  · simp only [h00, true_and, true_or, ↓reduceIte]
    let p0 : Fin 9 → Fin 9 := fun v => if v = root then root else v + 1
    have hflt : cycFilter root st = {p0} := by
      ext p; simp only [cycFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hst⟩
        have h0 := hst 0
        rw [h00.1] at h0
        dsimp only [cycHasStatus, cycPins, cycContains] at h0
        simp only [↓reduceIte] at h0
        funext v
        by_cases hv : v = root
        · simp [p0, hv, ht.1]
        · simp only [p0, hv, ↓reduceIte]
          rcases cycEdge root p v ht hv with h | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
          · exact h
          · exact absurd ⟨hv, hp⟩ h0.1
          · exact absurd ⟨hv, hp⟩ h0.2
      · rintro rfl
        refine ⟨cycTree_std root, fun i => ?_⟩
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · rw [h00.1]; dsimp only [cycHasStatus, cycPins, cycContains, p0]; simp only [↓reduceIte]
          constructor <;> rintro ⟨hv, hp⟩ <;> simp [hv] at hp
        · rw [h00.2]; dsimp only [cycHasStatus, cycPins, cycContains, p0]; simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
          constructor <;> rintro ⟨hv, hp⟩ <;> simp [hv] at hp
    rw [hflt, Finset.sum_singleton, cycProd_one root p0 (cycTree_std root)]
  · by_cases hFT : st 0 = some false ∧ st 1 = some true
    · simp only [hFT, true_and, or_true, ↓reduceIte]
      let pFT : Fin 9 → Fin 9 := fun v => if v = root then root else if v = 2 then 0 else v + 1
      have hpFT_tree : cycIsTree root pFT := by
        refine ⟨by simp [pFT], fun v hv => ?_, fun v => ?_⟩
        · dsimp only [pFT]; simp only [hv, ↓reduceIte]
          by_cases hv2 : v = 2 <;> simp [hv2, cycRates]
        · rcases hr01 with rfl | rfl <;> fin_cases v
          · exact ⟨0, rfl⟩
          · exact ⟨2, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨6, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨2, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨1, by decide⟩
          · exact ⟨0, rfl⟩
          · exact ⟨2, by decide⟩
          · exact ⟨7, by decide⟩
          · exact ⟨6, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨2, by decide⟩
      have hflt : cycFilter root st = {pFT} := by
        ext p; simp only [cycFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hst⟩
          have h0 := hst 0; rw [hFT.1] at h0
          dsimp only [cycHasStatus, cycPins, cycContains] at h0; simp only [↓reduceIte] at h0
          funext v
          by_cases hv : v = root
          · simp [pFT, hv, ht.1]
          · simp only [pFT, hv, ↓reduceIte]
            by_cases hv2 : v = 2
            · simp only [hv2, ↓reduceIte]; exact h0.1.2
            · simp only [hv2, ↓reduceIte]
              rcases cycEdge root p v ht hv with h | ⟨rfl, hp⟩ | ⟨h2, _⟩
              · exact h
              · exact absurd ⟨hv, hp⟩ h0.2
              · exact absurd h2 hv2
        · rintro rfl
          refine ⟨hpFT_tree, fun i => ?_⟩
          have h2ne : (2 : Fin 9) ≠ root := by rcases hr01 with rfl | rfl <;> decide
          rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
          · rw [hFT.1]; dsimp only [cycHasStatus, cycPins, cycContains, pFT]; simp only [↓reduceIte]
            refine ⟨⟨h2ne, by simp [h2ne]⟩, fun ⟨h0ne, hp0⟩ => by simp [h0ne] at hp0⟩
          · rw [hFT.2]; dsimp only [cycHasStatus, cycPins, cycContains, pFT]; simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
            refine ⟨⟨h2ne, by simp [h2ne]⟩, fun ⟨h0ne, hp0⟩ => by simp [h0ne] at hp0⟩
      rw [hflt, Finset.sum_singleton, cycProd_one root pFT hpFT_tree]
    · simp only [h00, hFT, or_self, ↓reduceIte]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      simp only [cycFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases cycSt_swap root p st hp.2 with h | hTF | h
      · exact absurd h h00
      · -- Must be st 0 = some true, st 1 = some false; impossible for root ∈ {0, 1}!
        have h0 := hp.2 0; rw [hTF.1] at h0
        dsimp only [cycHasStatus, cycPins, cycContains] at h0; simp only [↓reduceIte] at h0
        rcases hr01 with rfl | rfl
        · exact absurd rfl h0.1.1
        · -- root = 1: p 0 = 2, and for v ∈ {2,3,4,5,6,7,8}, p v = v + 1, so p^[k] 0 ≠ 1 for all k!
          have hne2 : p 2 ≠ 0 := fun hp2 => h0.2 ⟨by decide, hp2⟩
          have hstep_p : ∀ v : Fin 9, v ≠ 1 → v ≠ 0 → p v = v + 1 := by
            intro v hv1 hv0
            rcases cycEdge 1 p v hp.1 hv1 with h | ⟨hv, _⟩ | ⟨rfl, hp2⟩
            · exact h
            · exact absurd hv hv0
            · exact absurd hp2 hne2
          have hne1 : ∀ k, p^[k] 0 ≠ 1 := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              by_cases hk0 : p^[k] 0 = 0
              · rw [hk0, h0.1.2]; decide
              · rw [hstep_p _ ih hk0]
                -- p^[k] 0 + 1 = 1 ↔ p^[k] 0 = 0, contradiction!
                intro heq
                exact hk0 (by have : p^[k] 0 + 1 - 1 = 1 - 1 := congr_arg (· - 1) heq; simpa using this)
          rcases hp.1.2.2 0 with ⟨k, hk⟩
          exact absurd hk (hne1 k)
      · exact absurd h hFT

private lemma cycTau_B (root : Fin 9) (hr01 : ¬ (root = 0 ∨ root = 1)) : cycTau root = cycVB := by
  classical
  have hr0 : root ≠ 0 := fun h => hr01 (Or.inl h)
  have hr1 : root ≠ 1 := fun h => hr01 (Or.inr h)
  funext st
  dsimp only [cycTau, cycVB]
  by_cases h00 : st 0 = none ∧ st 1 = none
  · simp only [h00, true_and, true_or, ↓reduceIte]
    let p0 : Fin 9 → Fin 9 := fun v => if v = root then root else v + 1
    have hflt : cycFilter root st = {p0} := by
      ext p; simp only [cycFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hst⟩
        have h0 := hst 0; rw [h00.1] at h0
        dsimp only [cycHasStatus, cycPins, cycContains] at h0; simp only [↓reduceIte] at h0
        funext v
        by_cases hv : v = root
        · simp [p0, hv, ht.1]
        · simp only [p0, hv, ↓reduceIte]
          rcases cycEdge root p v ht hv with h | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
          · exact h
          · exact absurd ⟨hv, hp⟩ h0.1
          · exact absurd ⟨hv, hp⟩ h0.2
      · rintro rfl
        refine ⟨cycTree_std root, fun i => ?_⟩
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · rw [h00.1]; dsimp only [cycHasStatus, cycPins, cycContains, p0]; simp only [↓reduceIte]
          constructor <;> rintro ⟨hv, hp⟩ <;> simp [hv] at hp
        · rw [h00.2]; dsimp only [cycHasStatus, cycPins, cycContains, p0]; simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
          constructor <;> rintro ⟨hv, hp⟩ <;> simp [hv] at hp
    rw [hflt, Finset.sum_singleton, cycProd_one root p0 (cycTree_std root)]
  · by_cases hTF : st 0 = some true ∧ st 1 = some false
    · simp only [hTF, true_and, or_true, ↓reduceIte]
      let pTF : Fin 9 → Fin 9 := fun v => if v = root then root else if v = 0 then 2 else v + 1
      have hpTF_tree : cycIsTree root pTF := by
        refine ⟨by simp [pTF], fun v hv => ?_, fun v => ?_⟩
        · dsimp only [pTF]; simp only [hv, ↓reduceIte]
          by_cases hv0 : v = 0 <;> simp [hv0, cycRates]
        · -- Check reachability to root ∈ {2,3,4,5,6,7,8}: finite check!
          fin_cases root
          · exact absurd rfl hr0
          · exact absurd rfl hr1
          all_goals (
            fin_cases v <;> first
              | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
              | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
              | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩)
      have hflt : cycFilter root st = {pTF} := by
        ext p; simp only [cycFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, hst⟩
          have h0 := hst 0; rw [hTF.1] at h0
          dsimp only [cycHasStatus, cycPins, cycContains] at h0; simp only [↓reduceIte] at h0
          funext v
          by_cases hv : v = root
          · simp [pTF, hv, ht.1]
          · simp only [pTF, hv, ↓reduceIte]
            by_cases hv0 : v = 0
            · simp only [hv0, ↓reduceIte]; exact h0.1.2
            · simp only [hv0, ↓reduceIte]
              rcases cycEdge root p v ht hv with h | ⟨h0', _⟩ | ⟨rfl, hp2⟩
              · exact h
              · exact absurd h0' hv0
              · exact absurd ⟨hv, hp2⟩ h0.2
        · rintro rfl
          refine ⟨hpTF_tree, fun i => ?_⟩
          have h0ne : (0 : Fin 9) ≠ root := hr0.symm
          rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
          · rw [hTF.1]; dsimp only [cycHasStatus, cycPins, cycContains, pTF]; simp only [↓reduceIte]
            refine ⟨⟨h0ne, by simp [h0ne]⟩, fun ⟨h2ne, hp2⟩ => by simp [h2ne] at hp2⟩
          · rw [hTF.2]; dsimp only [cycHasStatus, cycPins, cycContains, pTF]; simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
            refine ⟨⟨h0ne, by simp [h0ne]⟩, fun ⟨h2ne, hp2⟩ => by simp [h2ne] at hp2⟩
      rw [hflt, Finset.sum_singleton, cycProd_one root pTF hpTF_tree]
    · simp only [h00, hTF, or_self, ↓reduceIte]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      simp only [cycFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases cycSt_swap root p st hp.2 with h | h | hFT
      · exact absurd h h00
      · exact absurd h hTF
      · -- Must be st 0 = some false, st 1 = some true; impossible for root ∉ {0, 1}!
        have h0 := hp.2 0; rw [hFT.1] at h0
        dsimp only [cycHasStatus, cycPins, cycContains] at h0; simp only [↓reduceIte] at h0
        have hp0 : p 0 = 1 := by
          rcases cycEdge root p 0 hp.1 hr0.symm with h | ⟨_, hp02⟩ | ⟨h20, _⟩
          · exact h
          · exact absurd ⟨hr0.symm, hp02⟩ h0.2
          · exact absurd h20 (by decide)
        have hp1 : p 1 = 2 := by
          rcases cycEdge root p 1 hp.1 hr1.symm with h | ⟨h10, _⟩ | ⟨h12, _⟩
          · exact h
          · exact absurd h10 (by decide)
          · exact absurd h12 (by decide)
        have hp2 : p 2 = 0 := h0.1.2
        have hcyc3 : ∀ k, p^[k] 0 = 0 ∨ p^[k] 0 = 1 ∨ p^[k] 0 = 2 := by
          intro k; induction k with
          | zero => left; rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with h | h | h
            · right; left; rw [h, hp0]
            · right; right; rw [h, hp1]
            · left; rw [h, hp2]
        rcases hp.1.2.2 0 with ⟨k, hk⟩
        rcases hcyc3 k with h | h | h
        · exact False.elim (hr0 (hk.symm.trans h))
        · exact False.elim (hr1 (hk.symm.trans h))
        · exact False.elim (h0.1.1 (h.symm.trans hk))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro htarget
  have hdim := htarget 9 cycRates cycPins (by omega) cycRates_nonneg cycRates_irred
    cycPins_valid cycPins_sym2_inj cycRates_del_irred
  have hdim' : Module.finrank ℝ (Submodule.span ℝ (Set.range cycTau)) = 3 := by
    have htau_eq : cycTau = (fun root status =>
        ∑ parent ∈ Finset.univ.filter (fun parent : Fin 9 → Fin 9 =>
            (parent root = root ∧ (∀ v, v ≠ root → 0 < cycRates v (parent v)) ∧ ∀ v, ∃ k, parent^[k] v = root) ∧
            ∀ i, let forward := (cycPins i).1 ≠ root ∧ parent (cycPins i).1 = (cycPins i).2
                 let backward := (cycPins i).2 ≠ root ∧ parent (cycPins i).2 = (cycPins i).1
                 match status i with
                 | none => ¬ forward ∧ ¬ backward
                 | some true => forward ∧ ¬ backward
                 | some false => backward ∧ ¬ forward),
          ∏ v ∈ Finset.univ.erase root, cycRates v (parent v)) := by
      funext root st
      dsimp only [cycTau]
      congr 1
      ext p
      simp [cycFilter, cycIsTree, cycHasStatus, cycContains]
    rw [htau_eq]
    exact hdim
  have htau_two : ∀ root : Fin 9, cycTau root = cycVA ∨ cycTau root = cycVB := by
    intro root
    by_cases hr01 : root = 0 ∨ root = 1
    · exact Or.inl (cycTau_A root hr01)
    · exact Or.inr (cycTau_B root hr01)
  have hsub : Submodule.span ℝ (Set.range cycTau) ≤ Submodule.span ℝ ({cycVA, cycVB} : Set ((Fin 2 → Option Bool) → ℝ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    rcases htau_two r with h | h
    · rw [h]; exact Submodule.subset_span (by simp)
    · rw [h]; exact Submodule.subset_span (by simp)
  have hle2 : Module.finrank ℝ (Submodule.span ℝ (Set.range cycTau)) ≤ 2 := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range cycTau))
        ≤ Module.finrank ℝ (Submodule.span ℝ ({cycVA, cycVB} : Set ((Fin 2 → Option Bool) → ℝ))) :=
          Submodule.finrank_mono hsub
      _ ≤ ({cycVA, cycVB} : Finset ((Fin 2 → Option Bool) → ℝ)).card := by
          have h := finrank_span_le_card (R := ℝ) ({cycVA, cycVB} : Set ((Fin 2 → Option Bool) → ℝ))
          simpa using h
      _ ≤ 2 := Finset.card_le_two
  exact absurd hdim' (by omega)
