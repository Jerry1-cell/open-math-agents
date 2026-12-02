import PrefixList

namespace E19Rank

/-- Arithmetic of @animeinc's two-case equitable tail in note #969890.
In this single right fiber, shifted labels 0 and 1 are reserved. Remaining
labels equal two plus the De Werra color, counted by its two quotient bounds.
The bonus is arbitrary and may vary when this lemma is applied to each fiber. -/
theorem equitable_tail_prefix {A : Type*} [Fintype A] (phi : A → ℕ)
    (k u d bonus : ℕ) (hu : 3 ≤ u) (hk : u ≤ k)
    (degree : Fintype.card A + d = k) (upper : ∀ e, phi e < u)
    (one : 1 ≤ d + bonus)
    (coverage : 2 ≤ (Finset.univ.filter fun e => phi e < 2).card + d + bonus)
    (equitable : ∀ c : Fin (u-2),
      let N := (Finset.univ.filter fun e => 2 ≤ phi e).card
      let mult := (Finset.univ.filter fun e => phi e = c.val+2).card
      N / (u-2) ≤ mult ∧ mult ≤ N / (u-2) + 1) :
    ∀ j, 1 ≤ j → j ≤ u → j - (d + bonus) ≤ (Finset.univ.filter fun e => phi e < j).card := by
  classical
  intro j hj hju
  by_cases first : j < 2
  · omega
  let N := (Finset.univ.filter fun e => 2 ≤ phi e).card
  let lo := Finset.univ.filter fun e => phi e < 2
  let mid := Finset.univ.filter fun e => 2 ≤ phi e ∧ phi e < j
  let pre := Finset.univ.filter fun e => phi e < j
  change j - (d + bonus) ≤ pre.card
  by_cases large : u-2 ≤ N
  · have pos : 0 < N / (u-2) := Nat.div_pos large (by omega)
    have contained : Finset.Ico 2 j ⊆ mid.image phi := by
      intro i hi
      obtain ⟨hi2,hij⟩ := Finset.mem_Ico.mp hi
      let c : Fin (u-2) := ⟨i-2,by omega⟩
      have hc : c.val+2 = i := by dsimp [c]; omega
      have heq := (equitable c).1
      change N / (u-2) ≤ (Finset.univ.filter fun e => phi e = c.val+2).card at heq
      rw [hc] at heq
      obtain ⟨e,he⟩ := Finset.card_pos.mp (pos.trans_le heq)
      have hphi := (Finset.mem_filter.mp he).2
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hphi ▸ ⟨hi2,hij⟩⟩,hphi⟩
    have enough : j-2 ≤ mid.card := by
      simpa only [Nat.card_Ico] using (Finset.card_le_card contained).trans Finset.card_image_le
    have dis : Disjoint lo mid := by
      apply Finset.disjoint_left.mpr
      intro e he hm
      exact (Finset.mem_filter.mp he).2.not_ge (Finset.mem_filter.mp hm).2.1
    have eq : lo ∪ mid = pre := by
      ext e
      simp only [lo,mid,pre,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    have htotal := Finset.card_union_of_disjoint dis
    rw [eq] at htotal
    change 2 ≤ lo.card + d + bonus at coverage
    omega
  · let high := Finset.univ.filter fun e => j ≤ phi e
    have hdiv : N / (u-2) = 0 := Nat.div_eq_of_lt (by omega)
    have inj : Set.InjOn phi ↑high := by
      intro e he f _ h
      have he' : j ≤ phi e := (Finset.mem_filter.mp he).2
      let c : Fin (u-2) := ⟨phi e-2,by have := upper e; omega⟩
      have hc : c.val+2 = phi e := by dsimp [c]; omega
      have hc1 := (equitable c).2
      change (Finset.univ.filter fun a => phi a = c.val+2).card ≤ N / (u-2) + 1 at hc1
      rw [hdiv,hc] at hc1
      exact Finset.card_le_one.mp hc1 e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
        f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩)
    have maps : Set.MapsTo phi (↑high : Set A) ↑(Finset.Ico j u) :=
      fun e he => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp he).2,upper e⟩
    have hc : high.card ≤ u-j := by
      simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn phi maps inj
    have split : pre.card + high.card = Fintype.card A := by
      simpa [pre,high] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun e => phi e < j))
    omega

/-- Glue the reserved labels and the zero-based colors of the complement. -/
def splitLabel {A : Type*} [DecidableEq A] {D : ℕ} (early : Finset A)
    (label : A → ℕ) (color : A → Fin D) (e : A) : ℕ :=
  if e ∈ early then label e else (color e).val + 2

theorem prefix_of_equitable_complement {A : Type*} [Fintype A] [DecidableEq A]
    (k u d bonus : ℕ) (early : Finset A) (label : A → ℕ) (color : A → Fin (u-2))
    (hu : 3 ≤ u) (hk : u ≤ k) (degree : Fintype.card A + d = k)
    (early_lt : ∀ e ∈ early, label e < 2)
    (one : 1 ≤ d + bonus) (coverage : 2 ≤ early.card + d + bonus)
    (equitable : ∀ c,
      let residual := Finset.univ \ early
      let n := (residual.filter fun e => color e = c).card
      residual.card / (u-2) ≤ n ∧ n ≤ residual.card / (u-2) + 1) :
    ∀ j, 1 ≤ j → j ≤ u → j - (d + bonus) ≤
      (Finset.univ.filter fun e => splitLabel early label color e < j).card := by
  classical
  let phi := splitLabel early label color
  have hsmall : Finset.univ.filter (fun e => phi e < 2) = early := by
    ext e
    by_cases h : e ∈ early
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,phi,splitLabel,if_pos h]
      exact ⟨fun _ => h,fun _ => early_lt e h⟩
    · simp [phi,splitLabel,h]
  have hbig : Finset.univ.filter (fun e => 2 ≤ phi e) = Finset.univ \ early := by
    ext e
    by_cases h : e ∈ early
    · simp [phi,splitLabel,h,(early_lt e h).not_ge]
    · simp [phi,splitLabel,h]
  have hmult (c : Fin (u-2)) : Finset.univ.filter (fun e => phi e = c.val+2) =
      (Finset.univ \ early).filter (fun e => color e = c) := by
    ext e
    by_cases h : e ∈ early
    · have hn : label e ≠ c.val+2 := by have := early_lt e h; omega
      simp [phi,splitLabel,h,hn]
    · simp [phi,splitLabel,h,Fin.ext_iff]
  have upper (e : A) : phi e < u := by
    by_cases h : e ∈ early
    · rw [show phi e = label e by simp [phi,splitLabel,h]]
      have := early_lt e h
      omega
    · have := (color e).isLt
      simp [phi,splitLabel,h]
      omega
  apply equitable_tail_prefix phi k u d bonus hu hk degree upper one
  · simpa only [hsmall] using coverage
  · intro c
    simp only [hbig,hmult]
    exact equitable c

def earlyFiber {E Y : Type*} [Fintype E] [DecidableEq E] [DecidableEq Y]
    (right : E → Y) (early : Finset E) (y : Y) : Finset (Fiber right y) :=
  Finset.univ.filter fun e => e.val ∈ early

/-- Apply a supplied De Werra coloring of the complement. Its values on early
edges are ignored. The numeral two is the maximum left deficiency. -/
theorem list_coloring_of_equitable_complement {E X Y C : Type*} [Fintype E]
    [DecidableEq E] [DecidableEq Y] [Nonempty C]
    (left : E → X) (right : E → Y) (lists : E → Finset C)
    (k u : ℕ) (hu : 3 ≤ u) (hk : u ≤ k) (dx : X → ℕ) (dy bonus : Y → ℕ)
    (early : Finset E) (label : E → ℕ) (color : E → Fin (u-2))
    (slots : ∀ e ∈ early, dx (left e) ≤ label e ∧ label e < 2)
    (max_dx : ∀ e, dx (left e) ≤ 2)
    (early_inj : ∀ e ∈ early, ∀ f ∈ early, left e = left f → label e = label f → e = f)
    (tail_inj : ∀ e ∉ early, ∀ f ∉ early, left e = left f → color e = color f → e = f)
    (degree : ∀ y, Fintype.card (Fiber right y) + dy y = k)
    (one : ∀ y, 1 ≤ dy y + bonus y)
    (coverage : ∀ y, 2 ≤ (earlyFiber right early y).card + dy y + bonus y)
    (sizes : ∀ e, k + bonus (right e) ≤ (lists e).card + dx (left e))
    (equitable : ∀ y (c : Fin (u-2)),
      let residual := Finset.univ \ earlyFiber right early y
      let n := (residual.filter fun e => color e.val = c).card
      residual.card / (u-2) ≤ n ∧ n ≤ residual.card / (u-2) + 1) :
    ∃ g : E → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (left e = left f ∨ right e = right f) → g e ≠ g f := by
  classical
  let phi := splitLabel early label color
  let row (e : E) := phi e - dx (left e)
  have limits (e : E) : dx (left e) ≤ phi e ∧ phi e < u := by
    by_cases h : e ∈ early
    · rw [show phi e = label e by simp [phi,splitLabel,h]]
      obtain ⟨hl,hr⟩ := slots e h
      exact ⟨hl,by omega⟩
    · rw [show phi e = (color e).val+2 by simp [phi,splitLabel,h]]
      have := max_dx e
      have := (color e).isLt
      constructor <;> omega
  have shift (e : E) : row e + dx (left e) = phi e := Nat.sub_add_cancel (limits e).1
  apply list_coloring_of_shifted_prefix left right row lists k u dx dy bonus hk _ degree _ sizes
  · intro y j hj hju
    have hpref :=  prefix_of_equitable_complement k u (dy y) (bonus y) (earlyFiber right early y)
      (fun e => label e.val) (fun e => color e.val) hu hk (degree y)
      (fun e h => (slots _ (Finset.mem_filter.mp h).2).2) (one y) (coverage y) (equitable y)
      j hj hju
    simpa only [shift,phi,splitLabel,earlyFiber,Finset.mem_filter,Finset.mem_univ,true_and] using hpref
  · intro e f hleft hrow
    have heq : phi e = phi f := by rw [← shift,← shift f,hleft,hrow]
    by_cases he : e ∈ early <;> by_cases hf : f ∈ early
    · exact early_inj e he f hf hleft (by simpa [phi,splitLabel,he,hf] using heq)
    · have := (slots e he).2
      simp only [phi,splitLabel,if_pos he,if_neg hf] at heq
      omega
    · have := (slots f hf).2
      simp only [phi,splitLabel,if_neg he,if_pos hf] at heq
      omega
    · exact tail_inj e he f hf hleft (Fin.ext (by simpa [phi,splitLabel,he,hf] using heq))
  · intro e
    rw [shift]
    exact (limits e).2

#print axioms list_coloring_of_equitable_complement
end E19Rank
