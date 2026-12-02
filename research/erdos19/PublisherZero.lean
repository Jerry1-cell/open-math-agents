import ZeroAssembly
import ZeroHigh

/-! The exact two unpublished engine types supplied by @animeinc in Erdős 19 note #974249. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical

abbrev PublishedEquitable (n : ℕ) : Prop := ∀ (E : Finset (Fin n × Fin n)) (D : ℕ)
    (_hD : 1 ≤ D)
    (_hL : ∀ a : Fin n, (E.filter (fun e => e.1 = a)).card ≤ D)
    (_hkonig : ∀ (α β : Type) [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
      (H : Finset (α × β)) (d : ℕ),
      (∀ a, (H.filter (fun e => e.1 = a)).card ≤ d) →
      (∀ b, (H.filter (fun e => e.2 = b)).card ≤ d) →
      ∃ c : H → Fin d,
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
        (∀ e₁ e₂ : H, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂)),
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ b : Fin n, ∀ γ : Fin D,
        (E.filter (fun e => e.2 = b)).card / D ≤
          (E.attach.filter (fun e => e.1.2 = b ∧ c e = γ)).card ∧
        (E.attach.filter (fun e => e.1.2 = b ∧ c e = γ)).card ≤
          (E.filter (fun e => e.2 = b)).card / D + 1)

abbrev PublishedMatching (n : ℕ) : Prop := ∀ (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (_hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (_hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hu2 : 2 ≤ (Finset.univ \ b).card)
    (_hUge2 : 2 ≤ ((Finset.univ \ b).filter (fun y =>
      2 ≤ (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
        (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card)).card),
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ I₀ ⊆ LU,
      (∀ e ∈ I₀, Disjoint e b) ∧
      (∀ e₁ ∈ I₀, ∀ e₂ ∈ I₀, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ y ∈ U, (LU.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)).card ≤ 1 →
        ((LU \ I₀).filter (fun a => y ∈ a)).card ≤ U.card - 2)

variable {n : ℕ}

theorem equitableOn_from_publisher (engine : PublishedEquitable n)
    (L : Finset (Line n)) (b : Line n) (D : ℕ) (hD : 1 ≤ D) : EquitableOn L b D := by
  classical
  intro R _ bound
  let raw : (↥b × ↥(outside b)) ↪ (Fin n × Fin n) :=
    ⟨fun q => (q.1.val,q.2.val),fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  let S := R.map raw
  have row (x : Fin n) : (S.filter fun q => q.1=x).card ≤ D := by
    rw [show S = R.map raw from rfl,filter_map,card_map]
    by_cases hx : x ∈ b
    · have same : R.filter ((fun q : Fin n × Fin n => q.1=x) ∘ raw) =
          R.filter (fun q => q.1 = ⟨x,hx⟩) := by
        apply filter_congr
        intro q _
        exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      rw [same]; exact bound ⟨x,hx⟩
    · have eq : R.filter ((fun q : Fin n × Fin n => q.1=x) ∘ raw) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q h
        have eq := (mem_filter.mp h).2
        change q.1.val=x at eq
        exact hx (eq ▸ q.1.property)
      rw [eq]; exact Nat.zero_le _
  obtain ⟨c,cinj,balanced⟩ := engine S D hD row
    (fun _ _ _ _ _ _ H d hl hr => E19AsympBlock.bipartite_edge_coloring H d hl hr)
  let c' (q : Fin n × Fin n) := if h : q∈S then c ⟨q,h⟩ else ⟨0,by omega⟩
  have hcol {q} (hq : q∈R) : raw q ∈ S := mem_map_of_mem raw hq
  refine ⟨fun q => c' (raw q),?_,?_⟩
  · intro e he f hf hl eq
    by_contra ne
    have hn : (⟨raw e,hcol he⟩ : ↥S) ≠ ⟨raw f,hcol hf⟩ :=
      fun h => ne (raw.injective (congrArg Subtype.val h))
    exact cinj _ _ hn (congrArg Subtype.val hl) (by simpa [c',hcol he,hcol hf] using eq)
  · intro y i
    have count : (S.attach.filter (fun q => q.val.2=y.val ∧ c q=i)).card =
        ((S.filter (fun q => q.2=y.val)).filter (fun q => c' q=i)).card := by
      apply card_bij (fun e _ => e.val)
      · intro e he
        obtain ⟨hy,hi⟩ := (mem_filter.mp he).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨e.property,hy⟩,by simpa [c',e.property] using hi⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro q hq
        obtain ⟨h,hi⟩ := mem_filter.mp hq
        obtain ⟨h,hy⟩ := mem_filter.mp h
        exact ⟨⟨q,h⟩,mem_filter.mpr ⟨mem_attach ..,hy,by simpa [c',h] using hi⟩,rfl⟩
    have h := balanced y.val i
    rw [count] at h
    have rc (q : ↥b × ↥(outside b)) : (raw q).2 = y.val ↔ q.2 = y := Subtype.ext_iff.symm
    simpa only [S,filter_map,card_map,Function.comp_def,rc] using h

/-- Both engine parameters have the verbatim types of the publisher's public
signatures in #974249 after specializing their implicit n. -/
theorem one_extra_zero_from_publisher (matching : PublishedMatching n) (equitable : PublishedEquitable n)
    (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (cap : (ZeroColumns L b).card =
      2*(b.filter fun x => (incident (LU L b) x).card=0).card +
        (b.filter fun x => (incident (LU L b) x).card=1).card+1) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have eq (y : Fin n) : (LU L b).filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) =
      incident (attached L b) y := by ext; simp [incident,attached]; tauto
  obtain ⟨I,sub,dis,ind,low⟩ := matching L b lin cov (by change 2 ≤ (outside b).card; omega)
    (two_high_of_zero_deficit L b hb large lin cap)
  apply color_of_one_extra_zero_incidence L b hb large hu sizes lin cov db cap I sub dis ind
  · intro y hy hl
    exact low y hy ((eq y).symm ▸ hl)
  · exact equitableOn_from_publisher equitable L b _ (by omega)

#print axioms one_extra_zero_from_publisher
end JerryE19.ExceptionalH2
