import OMAStatements.S_oeis_a332604

-- Credit: @Cameron-Lyons using OpenAI Codex (gpt-6.3-astra).
-- The greedy process is due to Grytczuk, Kordulewski and Niewiadomski.
-- For the definition see OEIS A332603 and A332604.
namespace OMA.R_oeis_a332604_R1

open OMA.S_oeis_a332604

-- Modified by OpenAI Codex on 26 December 2026.
-- Extract only the exact first hypothesis of PR 333472 for comparison.
def H1 : Prop := ∀ n w, run n = some w → ∀ i : ℕ,
  (w.drop i).take 21 ≠ [3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2]

end OMA.R_oeis_a332604_R1
