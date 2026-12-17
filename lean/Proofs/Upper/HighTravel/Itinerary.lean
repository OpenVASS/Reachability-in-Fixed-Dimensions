import Proofs.Upper.HighTravel.Readings

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {f g₁ g₂ : Row d}

variable {o e : Config d} {D₀ : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem slot_gain (hl : G.length ≤ L) (hv : BoundUpdates G V) (hn : Native G l z)
    (h : Slot G D₀) (hx : ∀ i ∈ S, stocks D₀.start i ≤ X) :
    ∃ U ⊆ S, ∃ cs, Supply G D₀.start.pc (S \ U) U cs ∧
      cs.flatten.length + cs.length ≤ nativeSize d l z ∧
      Below (S \ U) (stocks D₀.start) D₀.word (height d L V X) ∧
      ∃ u, Walk G D₀.start.pc u D₀.finish.pc ∧ effort u ≤ L*(1+V) := by
  have hg : Linked D₀.graph D₀.start.pc := by
    intro a ha
    have h₁ : D₀.instanceOf.control D₀.start.pc := Or.inl rfl
    have h₂ : D₀.instanceOf.control a.src := Or.inr (Or.inr ⟨_,ha,Or.inl rfl⟩)
    exact ⟨Instance.traffic h.strong h₁ h₂,Instance.traffic h.strong h₂ h₁⟩
  obtain ⟨U,hu,cs,hs,hb,ht⟩ := component_supply _ _ L V _ _ S hg
    ((clamp_length h.nodup h.sub).trans hl) (fun _ ha => hv _ (h.sub ha))
    (native_slots _ _ _ D₀ hn h)
  exact ⟨U,hu,cs,hs.mono h.sub,hb,ht X _ _ _ _ h.run.walk (actual h.run fun _ _ => rfl) hx,
    short_effort ⟨_,h.run.walk.mono h.sub⟩ hl hv⟩

theorem itinerary_high (hl : G.length ≤ L) (hv : BoundUpdates G V) (hn : Native G l z)
    (h : Itinerary js bs o w e) (hs : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hx : ∀ i ∈ S, stocks o i ≤ X) (T : ℕ) :
    ∃ I ⊆ S, Below (S \ I) (stocks o) w (routeHeight d L V X js.length) ∧
      ∃ g, High G o.pc e.pc S I g T (slope (listBudget d l z) S.card)
        (js.length*visitCost d L V l z T) := by
  induction h generalizing S X with
  | last J =>
    obtain ⟨U,hu,cs,hc,hm,ht,u,hw,he⟩ := slot_gain hl hv hn (hs J List.mem_cons_self) hx
    have hy := High.done G J.finish.pc (S \ U) T (slope (listBudget d l z) (S \ U).card) 0
    obtain ⟨y,hh⟩ := attach_visit hl hv hn hu hc hm hw (he.trans (Nat.le_add_right ..))
      (Finset.empty_subset _) hy
    rw [Finset.union_empty,Nat.add_zero] at hh
    rw [List.length_singleton,Nat.one_mul]
    exact ⟨_,hu,ht.mono (Finset.Subset.refl _) (Nat.le_add_right _ _),y,hh⟩
  | @step J js bs a b w e hf _ ih =>
    have hj := hs J List.mem_cons_self
    obtain ⟨U,hu,cs,hc,hm,ht,u,hw,he⟩ := slot_gain hl hv hn hj hx
    obtain ⟨ha,hb'⟩ := List.cons_subset.mp hb
    obtain ⟨I,hi,hy,y,hh⟩ := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb'
      (ht.next hj.run hf (hv a ha))
    have h₁ : Walk G J.finish.pc [a] b.pc := by
      rw [hf.1,hf.2.1]
      exact Walk.single ha
    have h₂ : effort (u ++ [a]) ≤ L*(1+V)+(1+V) := by
      rw [effort_append]
      exact Nat.add_le_add he (by simpa using effort_le h₁.subset hv)
    obtain ⟨g,hg⟩ := attach_visit hl hv hn hu hc hm (hw.append h₁) h₂ hi hh
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (js.length * _)]
    refine ⟨U ∪ I,Finset.union_subset hu (hi.trans Finset.sdiff_subset),?_,g,hg⟩
    rw [routeHeight]
    have h₃ := (Nat.le_add_right (height d L V X) V).trans (route_ge d L V _ js.length)
    rw [show S \ (U ∪ I) = (S \ U) \ I by ext; simp; tauto]
    exact (ht.mono Finset.sdiff_subset le_rfl).across hj.run hf hy h₃

theorem high_travel : HighTravel := by
  intro d G p q L V l z T X w x S hl hv hn hw hs hx
  obtain ⟨o,e,rfl,rfl,hr,hx',_⟩ := paid hw hv hs 0
  obtain ⟨js,bs,h⟩ := component_split _ _ _ _ hr
  have hd : js.length ≤ L+1 := h.count.trans (Nat.succ_le_succ hl)
  have ha (i) (hi : i ∈ S) : stocks o i ≤ X := (hx' _ hi).le.trans (hx _ hi)
  obtain ⟨I,hi,hb,g,hg⟩ := itinerary_high hl hv hn h.itinerary h.slots h.bridges ha T
  refine ⟨I,hi,?_,g,hg.mono (slope_le _ _) (Nat.mul_le_mul_right _ hd)⟩
  exact (hb.change (fun _ h => hx' _ (Finset.mem_sdiff.mp h).1)).mono
    (Finset.Subset.refl _) (route_mono _ _ _ _ hd)

end VASS.Ordinary.Travel
