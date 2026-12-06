import LocalWindow
namespace OMA.DyadicWindow
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem six_bits : ∀ d : ZMod 64, forbidden 64 d 23 = ∅ := by decide
end OMA.DyadicWindow
