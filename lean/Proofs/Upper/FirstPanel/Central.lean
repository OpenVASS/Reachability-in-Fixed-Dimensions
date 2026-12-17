import Proofs.Upper.FirstPanel.Short

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L B D : ℕ} {G w u v : List (Arc d)} {J : Finset (Fin d)}
  {F : Fin l → Journey d} {Z : Fin (l+1) → ℕ} {t : Fin l → List (Arc d)}
  {A : Spine d l r}


namespace MiddleData

variable {C : Fin l → Fin r → List (Arc d)} {T a : Fin l → List (Arc d)}

theorem valid (h : MiddleData G J F Z t L) (hs : Sizes L B)
    (hc : ∀ k, AllCycles (F k).graph (C k)) (hr : r ≤ B)
    (ht : ∀ k, Tour (F k).graph (F k).start.pc (T k))
    (hl : ∀ k, (T k).length ≤ L*(2*L+1))
    (ha : ∀ k, Walk G (Z k.castSucc) (a k) (Z k.succ))
    (hb : ∀ k, (a k).length ≤ B) : (stem Z F T C a).Valid G J B := by
  refine ⟨h.dim.trans hs.size,h.count.trans hs.size,hr,
    fun e he i => (h.updates e he i).trans hs.size,?_,h.sub,?_,ha,
    fun k => (hc k).1,?_,?_,?_⟩
  · exact fun n b f => (h.minor (T := T) hc n b f).trans ((cap_le h.dim).trans hs.minor)
  · intro k
    exact (h.beginAt k ▸ ht k : Tour (F k).graph (Z k.castSucc) (T k))
  · intro k
    rw [← Spine.agree,space_eq hc]
    exact incl F k (closed_space (ht k).1)
  · intro k i hi
    refine ⟨h.support_zero k i hi (ht k).1,fun j => ?_⟩
    change effect (C k j) i = 0
    rcases (hc k).1 j with he|he
    · rw [he,effect_nil]
    obtain ⟨_,hw⟩ := he.1
    exact h.support_zero k i hi hw
  · intro k
    refine ⟨(hl k).trans hs.tours,hb k,fun j => ?_⟩
    change (C k j).length ≤ B
    rcases (hc k).1 j with he|he
    · simp [he]
    exact he.length_le.trans ((h.small k).trans hs.size)

theorem make (h : MiddleData G J F Z t L) (hs : Sizes L B) :
    ∃ r D, ∃ A : Spine d l r, MiddleBasis G J F Z t B D A := by
  choose C hc using fun k => padded _ (h.small k)
  choose T ht hl using fun k => short_tour (h.strong k) (h.small k)
  obtain ⟨D,hd⟩ := Spine.choose (stem Z F T C t)
  have hm : D ≤ cap L := by
    obtain ⟨n,b,f,_,_,rfl,_⟩ := hd
    exact (h.minor (T := T) hc n b f).trans (cap_le h.dim)
  choose a ha hb he using h.shorten hs hd.pos hm
  refine ⟨_,D,stem Z F T C a,rfl,rfl,h.valid hs hc hs.count ht hl ha hb,hd,space_eq hc,?_,he⟩
  intro k w hw
  obtain ⟨j,rfl⟩ := (hc k).2 w hw
  exact ⟨j,fun i => rfl⟩

end MiddleData

theorem central_paths : CentralPaths := by
  obtain ⟨a,h⟩ := MiddleData.sizes
  exact ⟨a,fun _ _ _ _ _ L g => g.make (h L)⟩

end VASS.Ordinary.Raw.Terminal
