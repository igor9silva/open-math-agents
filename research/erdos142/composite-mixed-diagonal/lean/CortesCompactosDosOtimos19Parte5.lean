import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte5
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_7_15 : ¬possible 21 382 (known 19) (family 21 18 4 7 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 15) 34 0x421458a2108506470a13c30d9244e941587056304528309c018114638e834348e3a0323a509f186d1013ca1182876182d9404ce03c0885340e02500211410890498022801110096a=true) ⟨xs,choices,ad⟩

private theorem case_7_16 : ¬possible 21 382 (known 19) (family 21 18 4 7 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 16) 35 0x455130041141187614094903638db143a16040607e7808206b1628081ac58a03047044bc808a5022284f94158b006800f0c8e9e020610a206310448255412d4108a08468250c111008a2=true) ⟨xs,choices,ad⟩

private theorem case_7_17 : ¬possible 21 382 (known 19) (family 21 18 4 7 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 17) 14 0x40f898010ca12600850e8484d10330622450ce681b2c440222011480956=true) ⟨xs,choices,ad⟩

private theorem case_7_18 : ¬possible 21 382 (known 19) (family 21 18 4 7 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 18) 8 0x4c008259c4128782d14279a108111008a6=true) ⟨xs,choices,ad⟩

private theorem case_8_8 : ¬possible 21 382 (known 19) (family 21 18 4 8 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 8) 5 0x20ab4805822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_8_9 : ¬possible 21 382 (known 19) (family 21 18 4 8 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 8 9) 36 0x86326009201440761c5f260080012480a242610224b0b8801c24651a1189194389e084e042ec911228a224319a16450fc30534c010e194c0d630ba202e8426ca02c089948060226c11a0096a=true)

private theorem case_8_10 : ¬possible 21 382 (known 19) (family 21 18 4 8 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 8 10) 93 0x5056000f26005300238a430420e2f9104c507228478a2fc808a801e0457941593002803724261e0a8f0100899480612224913850b5045d0832c417030af4805a4030517e30c82461062ec8116109c48068231481b038da047208228e0a88806047302340319a20630462200404114700e480592028e04808d0045e12018900a20a3044d0232d100a5071440c181b840f8605b084488194f06808bf04739035d201820ba401024028806838724019842bd201638bf084d84280116a10ca106e8226c11c6096a=true)

private theorem case_8_11 : ¬possible 21 382 (known 19) (family 21 18 4 8 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 11) 75 0x2402ca136506b14658e3692016900e48060c328719608f8206f023dc81ba500c4805022b9201608d808700437c11be900c4806a402c918638e20c71023e100405832145a160312016187640198430811a818dd18728837c41ba10e0086f863012016900e2c018622431d68009480616008808008950c44240392018504c440588228117a207848070627c311418a00c4d8426c213808dc045a823d812d4089b=true) ⟨xs,choices,ad⟩

private theorem case_8_12 : ¬possible 21 382 (known 19) (family 21 18 4 8 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 12) 57 0x404f084c882ac115e900b0476822c82112303e103408270213610f5087a2403011e6900f480724035201c307b48060e0acc0464017044d04260c01810ef0877023ccb006900f0c44a4038519820d4047a24035201c20c04806240385110900f0c45062803136109b084e023b8117008f90456824241136096a=true) ⟨xs,choices,ad⟩

private theorem case_8_13 : ¬possible 21 382 (known 19) (family 21 18 4 8 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 13) 52 0x109024031201c4884109024030a0ca680c0481024792018900e045a04420220e900d048302479201c18f4102f8e0a5201e289c1055921dd201c19050c818442022062901048f2403c50ca900e147c22089201e90101433042cc513810a00481822e0121808af084d824701136096a=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(7,15),(7,16),(7,17),(7,18),(8,8),(8,9),(8,10),(8,11),(8,12),(8,13)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_7_15
  · exact case_7_16
  · exact case_7_17
  · exact case_7_18
  · exact case_8_8
  · exact case_8_9
  · exact case_8_10
  · exact case_8_11
  · exact case_8_12
  · exact case_8_13

#print axioms checked
end CortesCompactosDosOtimos19Parte5
