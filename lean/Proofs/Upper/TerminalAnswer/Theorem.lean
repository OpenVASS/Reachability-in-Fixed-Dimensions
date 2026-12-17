import Proofs.Upper.TerminalAnswer.Combine

namespace VASS.Ordinary.Raw.Terminal

open Linear.Ordered

theorem terminal_answer : TerminalAnswer := by
  intro I J H X U _ _ _ _ _ d s c F M N P R W S T Q x w n z r E
    hn hf hm hp hs hx hv hu hsep hdes
  rcases Family.simultaneous F M w n z r E hv hu hsep hdes with h|h|h
  · exact .inl h
  · exact .inr (.inl (answer hn hf hm hp hs hx hv h))
  · exact .inr (.inr h)

end VASS.Ordinary.Raw.Terminal
