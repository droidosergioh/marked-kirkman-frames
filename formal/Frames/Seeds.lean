import Frames.Twos
import Frames.Fours
import Frames.Starters
import Frames.Nineteen
import Frames.FiveColumns
import Frames.OneBasis

/-! Four of the inputs in the short intervals are inflations. -/
namespace Frames
open Fintype
namespace Seeds

theorem f6_7 : Family 6 7 := f2_7.scale 3 (by decide)
theorem f6_10 : Family 6 10 := f2_10.scale 3 (by decide)
theorem f12_4 : Family 12 4 := f4_4.scale 3 (by decide)
theorem f12_10 : Family 12 10 := f4_10.scale 3 (by decide)

end Seeds

namespace Residues
theorem single {g w n : ℕ} (d : Family (w*g) n) (fill : Family g (w+1)) :
    Family g (w*n+1) := by
  have h := (Master.oneRow n).width (g:=g) (m:=w)
    (fun _ => by change Family (w*g) (card (Fin n)); rwa [card_fin])
    (fun _ => by simpa using fill)
  simpa [card_sigma] using h

end Residues
end Frames
