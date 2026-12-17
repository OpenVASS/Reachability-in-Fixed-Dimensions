import Proofs.Generator.Supply
import Proofs.Ports

/-! The cut really has five ordinary counters. A zero sum of a pair of
natural counters requires both physical coordinates to vanish. -/

namespace VASS.Gen

abbrev Live := Unit ⊕ Unit ⊕ Unit

def live : (n : ℕ) → Live → Sites n
  | 0, .inl a => .inl a
  | 0, .inr (.inl a) => .inr (.inl a)
  | 0, .inr (.inr a) => .inr (.inr (.inl a))
  | n+1, x => .inr (live n x)

theorem live_inj (n : ℕ) : Function.Injective (live n) := by
  induction n with
  | zero =>
    rintro (a|a|a) (b|b|b) <;> simp [live,Sites,BLoc]
  | succ n ih =>
    intro i j h
    exact ih (Sum.inr.inj h)

def ports (n : ℕ) : Ports → Locations n
  | .inl a => .inl (.inr (.inl a))
  | .inr (.inl a) => .inl (.inl a)
  | .inr (.inr x) => .inr (live n x)

theorem ports_inj (n : ℕ) : Function.Injective (ports n) := by
  rintro (a|a|a) (b|b|b) <;> simp [ports,(live_inj n).eq_iff]

theorem locations_card (n : ℕ) : Fintype.card (Locations n) = 2*(n+4) := by
  simp [Locations,CtrlLoc,PairLoc,sites_card];omega

theorem pooled_zero {v : Vec PairLoc} : pooled v = 0 ↔ ∀ i, v i = 0 := by
  change v (.inl ()) + v (.inr ()) = 0 ↔ _
  rw [Nat.add_eq_zero_iff]
  constructor
  · rintro ⟨hl,hr⟩ (⟨⟩|⟨⟩)
    · exact hl
    · exact hr
  · exact fun h => ⟨h _,h _⟩

def dark {n : ℕ} (v : Vec (Sites n)) := ∀ j, (¬ ∃ i, live n i = j) → v j = 0

theorem dark_iff {D : ℕ} (hD : 0 < D) (n : ℕ) (v : Vec (Sites n)) :
    dark v ↔ (load n D v).1 = blank n ∧ (load n D v).2.amt = 0 := by
  induction n with
  | zero =>
    let j : BLoc := .inr (.inr (.inr ()))
    change dark v ↔ [] = [] ∧ (v j:ℚ)/D = 0
    rw [and_iff_right rfl,div_eq_zero_iff]
    simp only [Nat.cast_eq_zero,hD.ne',or_false]
    constructor
    · intro h
      apply h
      rintro ⟨(i|i|i),e⟩ <;> simp [live,Sites,BLoc,j] at e
    · rintro h (a|a|a|⟨⟩) he
      · exact (he ⟨.inl a,rfl⟩).elim
      · exact (he ⟨.inr (.inl a),rfl⟩).elim
      · exact (he ⟨.inr (.inr a),rfl⟩).elim
      · exact h
  | succ n ih =>
    change dark v ↔ pooled (v ∘ Sum.inl) :: (load n D (v ∘ Sum.inr)).1 = blank (n+1) ∧
      (load n D (v ∘ Sum.inr)).2.amt = 0
    rw [blank_succ,List.cons.injEq,pooled_zero,and_assoc,← ih]
    constructor
    · intro h
      refine ⟨fun i => h (.inl i) ?_,fun j hj => h (.inr j) ?_⟩
      · rintro ⟨i,e⟩; cases e
      · rintro ⟨i,e⟩;exact hj ⟨i,Sum.inr.inj e⟩
    · rintro ⟨hl,hr⟩ (i|i) hi
      · exact hl i
      · exact hr i (fun ⟨j,e⟩ => hi ⟨j,congrArg Sum.inr e⟩)

theorem frozen_iff {n D : ℕ} (hD : 0 < D) (v : Vec (Locations n)) :
    Frozen (ports n) v ↔ (coreRead n D v).1.2.2 = 0 ∧
      (coreRead n D v).2.1 = blank n ∧ (coreRead n D v).2.2.amt = 0 := by
  let w : Vec PairLoc := fun i => v (.inl (.inr (.inr i)))
  change _ ↔ pooled w = 0 ∧ (load n D (v ∘ Sum.inr)).1 = blank n ∧
    (load n D (v ∘ Sum.inr)).2.amt = 0
  rw [pooled_zero,← dark_iff hD]
  constructor
  · intro h
    refine ⟨fun i => h (.inl (.inr (.inr i))) ?_,fun j hj => h (.inr j) ?_⟩
    · rintro ⟨(a|a|a),e⟩ <;> cases e
    · rintro ⟨(a|a|a),e⟩
      · cases e
      · cases e
      · exact hj ⟨a,Sum.inr.inj e⟩
  · rintro ⟨hl,hr⟩ ((a|a|a)|a) he
    · exact (he ⟨.inr (.inl a),rfl⟩).elim
    · exact (he ⟨.inl a,rfl⟩).elim
    · exact hl a
    · exact hr a (fun ⟨j,e⟩ => he ⟨.inr (.inr j),congrArg Sum.inr e⟩)

theorem load_zero (n D : ℕ) :
    load n D (zeros _) = (blank n,0) := by
  induction n with
  | zero => simp [load,bankRead,pairRead,liquid,zeros,Prod.mk_zero_zero]
  | succ n ih =>
    change (0::(load n D (zeros _)).1,(load n D (zeros _)).2) = _
    rw [ih,blank_succ]

theorem core_zero (n D : ℕ) : coreRead n D (zeros _) = zeroCore n :=
  Prod.ext rfl (load_zero _ _)

theorem live_read (n D : ℕ) (v : Vec (Sites n)) :
    (load n D v).2.m = (v (live n (.inl ())):ℚ)/D ∧
    (load n D v).2.t = (v (live n (.inr (.inl ()))):ℚ)/D ∧
    (load n D v).2.park = (v (live n (.inr (.inr ()))):ℚ)/D := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => exact ih (v ∘ Sum.inr)

open Pool

theorem cap_read {n D : ℕ} (hD : 0 < D) (v : Vec (Locations n)) :
    (D:ℚ)*(coreRead n D v).2.2.scale = cap (showPool (ports n) v) := by
  obtain ⟨hm,ht,hp⟩ := live_read n D (v ∘ Sum.inr)
  change (D:ℚ)*(load n D (v ∘ Sum.inr)).2.scale = _
  rw [Bank.scale,hm,ht,hp]
  simp only [showPool,ports,poolRead,pairRead,one,read4,read3,read2,cap,free,regs,tot2,
    Function.comp_apply,Nat.cast_add]
  field_simp
  ring

theorem outlet {n D z d C : ℕ} (hD : 0 < D) (v : Vec (Locations n))
    (h : coreRead n D v = ((d,z,0),blank n,held D C)) :
    Frozen (ports n) v ∧ showPool (ports n) v = (z,d,C,0,0) := by
  refine ⟨(frozen_iff hD v).mpr (by rw [h];exact ⟨rfl,rfl,rfl⟩),?_⟩
  have hc : ctrlRead (v ∘ Sum.inl) = (d,z,0) := congrArg Prod.fst h
  have hb : (load n D (v ∘ Sum.inr)).2 = held D C := congrArg (fun x : Core => x.2.2) h
  obtain ⟨hm,ht,hp⟩ := live_read n D (v ∘ Sum.inr)
  rw [hb] at hm ht hp
  have hn : (D:ℚ) ≠ 0 := by positivity
  simp only [held,Bank.m,Bank.t,Bank.park,div_left_inj' hn,eq_div_iff hn,zero_mul,
    Nat.cast_inj] at hm ht hp
  refine Prod.ext (congrArg (fun x : Triple => x.2.1) hc) (Prod.ext (congrArg (fun x : Triple => x.1) hc)
    (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact hm.symm
  · exact_mod_cast ht.symm
  · exact_mod_cast hp.symm

end VASS.Gen
