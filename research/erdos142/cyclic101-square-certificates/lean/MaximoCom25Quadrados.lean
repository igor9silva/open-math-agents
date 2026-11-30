import ExemploDosQuadrados25
import ConverteCotasQuadraticas
import CotaQ25Pagina000
import CotaQ25Pagina001
import CotaQ25Pagina002
import CotaQ25Pagina003
import CotaQ25Pagina004
import CotaQ25Pagina005
import CotaQ25Pagina006
import CotaQ25Pagina007
import CotaQ25Pagina008
import CotaQ25Pagina009
import CotaQ25Pagina010
import CotaQ25Pagina011
import CotaQ25Pagina012
import CotaQ25Pagina013
import CotaQ25Pagina014
import CotaQ25Pagina015
import CotaQ25Pagina018
import CotaQ25Pagina019
import CotaQ25Pagina020
import CotaQ25Pagina021
import CotaQ25Pagina022
import CotaQ25Pagina025
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
theorem all_pages : Pages 29 24 Erdos142DenseThirteen.required := by
  rintro ⟨p,hp⟩
  change ∃ g : Exclusion 29 24 18 p, Erdos142DenseThirteen.required p &&& g.mask = Erdos142DenseThirteen.required p
  interval_cases p
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact ⟨.empty _ _ _ 16, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 17, by decide +kernel⟩
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22
  · exact ⟨.empty _ _ _ 23, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 24, by decide +kernel⟩
  · exact page25
  · exact ⟨.empty _ _ _ 26, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 27, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 28, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 29, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 30, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 31, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 32, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 33, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 34, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 35, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 36, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 37, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 38, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 39, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 40, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 41, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 42, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 43, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 44, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 45, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 46, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 47, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 48, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 49, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 50, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 51, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 52, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 53, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 54, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 55, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 56, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 57, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 58, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 59, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 60, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 61, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 62, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 63, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 64, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 65, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 66, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 67, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 68, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 69, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 70, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 71, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 72, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 73, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 74, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 75, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 76, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 77, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 78, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 79, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 80, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 81, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 82, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 83, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 84, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 85, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 86, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 87, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 88, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 89, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 90, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 91, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 92, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 93, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 94, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 95, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 96, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 97, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 98, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 99, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 100, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 101, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 102, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 103, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 104, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 105, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 106, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 107, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 108, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 109, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 110, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 111, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 112, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 113, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 114, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 115, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 116, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 117, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 118, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 119, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 120, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 121, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 122, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 123, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 124, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 125, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 126, by decide +kernel⟩
  · exact ⟨.empty _ _ _ 127, by decide +kernel⟩
theorem upper (A : Finset G) (sf : Free A) (many : 25≤(half∩A).card) : A.card≤29 :=
  upper_of_pages (l:=13) (by decide) Erdos142DenseThirteen.required_word all_pages A sf many
theorem maximum : IsGreatest {n : ℕ | ∃ A : Finset G,Free A ∧ 25≤(half∩A).card ∧ A.card=n} 29 := by
  refine ⟨⟨witness25,square_witness25.1,square_witness25.2.2,square_witness25.2.1⟩,?_⟩
  rintro n ⟨A,sf,many,rfl⟩
  exact upper A sf many
#print axioms upper
#print axioms maximum
end CotaQ25
