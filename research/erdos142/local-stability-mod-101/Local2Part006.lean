import EmpacotaPalavras101
import Representantes101

/-! A local stability certificate for affine class 6 and deletion budget 2. -/
namespace Local2Part006
open Finset Erdos142Reduction Erdos142Classes Erdos142LocalPacking Erdos142PackingWords
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def V (w : ℕ) : Tree := .veto ((List.range 3).map (fun i =>
  let k := (w >>> (14*i))%16384
  ((k%101 : ℕ), (k/101 : ℕ))))
private def left : List G := [3,6,9,10,11,12,13,15,16,20,21,23,26,27,28,32,35,37,38,39,40,41,43,47,48,49,50,51,53,54,56,58,59,60,61,62,63,65,68,69,71,72,73,74,75,79,80,81,82,83,84,85,86,87,88,90,92,93,94,95,96,97,98,99,100,24,44,67,89,91]
private def certificate : Tree := (.split (V 380391293029) (.split (V 218508198090) (.split (V 136646907315) (.split (V 1278833295664) (.split (V 190862607447) (.split (V 1223268680084) (.split (V 245091522173) (.split (V 1899729323499) (.split (V 31421957612) (.split (V 354361344608) (.split (V 330987815619) (.split (V 1282445627460) (.split (V 112237578818) (.split (V 60950044157) (.split (V 86475998598) (.split (V 277048630982) (.split (V 277858848207) (.split (V 408671323931) (.split (V 198118836095) (.split (V 1010990832542) (.split (V 171823924318) (.split (V 300399218333) (.split (V 327244400714) (.split (V 302013144172) (.split (V 1276528204909) (.split (V 407875946065) (.split (V 2074053215826) (.split (V 2014690870965) (.split (V 625539030625) (.split (V 1410487322394) (.split (V 2021336126499) (.split (V 331322397634) (.split (V 201891731271) (.split (V 1411252934472) (.split (V 415028172617) (.split (V 1573601776975) (.split (V 1969048834918) (.split (V 983895738345) (.split (V 1255494618474) (.split (V 1282132432018) (.split (V 205116362192) (.split (V 1933343788596) (.split (V 256435789005) (.split (V 519727586510) (.split (V 1934165448224) (.split (V 2147874627171) (.split (V 679204658888) (.split (V 1522126757477) (.split (V 179931745953) (.split (V 1469995671643) (.split (V 2102524154002) (.split (V 1848295836429) (.split (V 2309212643322) (.split (V 1231445940344) (.split (V 2251706175737) (.split (V 1193611334081) (.split (V 2394003694168) (.split (V 1034921417026) (.split (V 2092341726170) (.split (V 1604758493606) (.split (V 2421352648763) (.split (V 1089200085514) (.split (V 929906986146) (.split (V 2658931051781) (.split (V 2126885513078) (.split (.split (V 167520503784) (.split (V 1228907742198) (.split (V 1524186743798) .room))) (.split (.split (V 570446940334) (.split (V 353834340845) .room)) (.split (.split (V 2389669234765) .room) .room))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem verified : checkFast 2 530178056180120394023351 certificate 0 0 left=true := by decide +kernel
private theorem base_ok : support 530178056180120394023351=representative 6 := by decide +kernel
private theorem outside_ok : ∀ x : G, x∉representative 6 → x∈left := by decide +kernel

theorem stable {A : Finset G} (free : Free A) (loss : (representative 6 \ A).card≤2) :
    (A \ representative 6).card≤2 := start_word free loss base_ok outside_ok verified

#print axioms stable
end Local2Part006
