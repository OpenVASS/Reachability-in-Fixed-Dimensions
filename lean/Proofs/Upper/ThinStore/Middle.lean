import Statements.SupportedMiddle
import Proofs.Upper.ThinStore.Parts

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {A : Middle d} {V P : Finset (Fin d)} {Y : ℕ}

theorem Used.small (h : Used F L) : SmallSpace (cycleSpace F.graph) (L*L) := by
  let S := {a : Row d | ∃ c, SimpleCycle F.graph c ∧ effect c = a}
  have he : liftRow '' S = Journey.effects F.graph := by
    ext v
    constructor
    · rintro ⟨a,⟨c,hc,rfl⟩,rfl⟩
      exact ⟨_,hc,rfl⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨effect c,⟨_,hc,rfl⟩,rfl⟩
  refine ⟨S,?_,by rw [he];rfl⟩
  rintro a ⟨c,hc,rfl⟩ i
  obtain ⟨_,hw⟩ := hc.1
  exact (effect_bound hw.subset i _ (fun _ ha => h.updates _ ha i)).trans
    (Nat.mul_le_mul_right _ (hc.length_le.trans h.length))

theorem LocalBound.restrict (h : LocalBound F L) (hs : Z.graph ⊆ F.graph) :
    LocalBound Z L :=
  ⟨fun _ ha => h.1 _ (hs ha),fun _ hg => h.2 _ (hg.trans hs)⟩

theorem Subpiece.natural (h : Subpiece F x w y) :
    (visit (support x w y)).Represents F.graph x y := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro i hi
    rw [above,if_neg (not_le.mpr ((cycleRank_mono h.sub).trans_lt hi))]
  · rintro a b k ⟨t,hr,ht⟩
    exact ⟨_,hr.mono h.sub,ht⟩

namespace Middle.Cut

theorem initial (h : A.Cut F P V X Y U) : Subpiece F F.start A.before A.first :=
  ⟨[],A.middle++A.rest,h.split.trans (List.append_assoc ..),.nil _,
    h.before_run,h.run.append h.rest_run⟩

theorem middle (h : A.Cut F P V X Y U) : Subpiece F A.first A.middle A.last :=
  ⟨_,_,h.split,h.before_run,h.run,h.rest_run⟩

theorem finalPart (h : A.Cut F P V X Y U) : Subpiece F A.last A.rest F.finish :=
  ⟨A.before++A.middle,[],h.split.trans (List.append_nil _).symm,
    h.before_run.append h.run,h.rest_run,.nil _⟩

theorem core_data (h : A.Cut F P V X Y U) (hf : Used F L) (he : cycleSpace F.graph ≤ H) :
    CoreData F A H L :=
  ⟨h.middle.used hf,(h.middle.used hf).small,h.middle.sub,(cycleSpace_mono h.middle.sub).trans he,
    fun _ g => g.restrict h.middle.sub,fun g => h.middle.framed g,h.middle.natural⟩

end Middle.Cut

theorem supported_middle : SupportedMiddle := by
  obtain ⟨a,ha⟩ := thin_store
  refine ⟨a,?_⟩
  intro d F J V P H L U X Y A hd hf he hj hp hv h M
  have hh := (ha F J H L U hd hf he hj).1
  obtain ⟨s,hs,ls⟩ := hh _ _ _ h.initial (h.left.thin hp)
  obtain ⟨t,ht,rt⟩ := hh _ _ _ h.finalPart ((h.right.thin hv).of_back h.rest_run)
  have hc := h.core_data hf he
  refine ⟨hc,s,t,⟨hs,ht,ls,rt,fun r hr => ⟨ls.last.trans hr.first.symm,
    hr.last.trans rt.first.symm,Chain.bind ls (Chain.bind hr rt)⟩⟩,?_⟩
  exact or_iff_not_imp_left.mpr fun hne => dim_lt (lt_of_le_of_ne hc.space hne)

end VASS.Ordinary.Raw.Terminal
