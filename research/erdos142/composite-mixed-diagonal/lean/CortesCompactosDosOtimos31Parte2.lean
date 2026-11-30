import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos31Parte2
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_10_19 : ¬possible 33 994 (known 31) (family 33 30 4 10 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 10 19) 11 0xc72814a8f012780882a2814cc126a093382f08150c0939=true) ⟨xs,choices,ad⟩

private theorem case_10_20 : ¬possible 33 994 (known 31) (family 33 30 4 10 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 10 20) 8 0x4802024e01506f00f0552bc04012b60939=true) ⟨xs,choices,ad⟩

private theorem case_10_21 : ¬possible 33 994 (known 31) (family 33 30 4 10 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 10 21) 7 0x3c049e022095d049c82b2015480bc2=true) ⟨xs,choices,ad⟩

private theorem case_10_22 : ¬possible 33 994 (known 31) (family 33 30 4 10 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 10 22) 11 0x101e451a4092c780a02b9c1784113b089f024e412be0ac3=true) ⟨xs,choices,ad⟩

private theorem case_10_23 : ¬possible 33 994 (known 31) (family 33 30 4 10 23) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 10 23) 16 0x549bae3d090f4793b2c6da62317004092d780a82c181784113b089f024e412c20ae2=true) ⟨xs,choices,ad⟩

private theorem case_11_17 : ¬possible 33 994 (known 31) (family 33 30 4 11 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 17) 25 0x215878079a650c45e81b309253c038c208414078083c03822f8f0110905825d422ce120604ba028a82458122b05260256017840a48=true) ⟨xs,choices,ad⟩

private theorem case_11_18 : ¬possible 33 994 (known 31) (family 33 30 4 11 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 18) 27 0x1058c4452f00f44dc1c7b0348e1a2978083c03882b4097a78088689c34961a4d05243c045e0241a2804bb0292414d61249092502f0814ce0958=true) ⟨xs,choices,ad⟩

private theorem case_11_19 : ¬possible 33 994 (known 31) (family 33 30 4 11 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 19) 23 0x3c039e020097c78098297412ae097c3026161d4e02080142c161800822ae0978053402a2822b0126a093482f08150c0958=true) ⟨xs,choices,ad⟩

private theorem case_11_20 : ¬possible 33 994 (known 31) (family 33 30 4 11 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 20) 9 0xf0117809bc050150e1289094402aa417840958=true) ⟨xs,choices,ad⟩

private theorem case_11_21 : ¬possible 33 994 (known 31) (family 33 30 4 11 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 21) 7 0x2b1c84540aa378093c04c12f80958=true) ⟨xs,choices,ad⟩

private theorem case_11_22 : ¬possible 33 994 (known 31) (family 33 30 4 11 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 22) 6 0x17800ae5780a3c04c12fc0958=true) ⟨xs,choices,ad⟩

private theorem case_11_23 : ¬possible 33 994 (known 31) (family 33 30 4 11 23) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 23) 18 0x1a062b89a70169a495308e4153247182618f086094e780b82c181784115e08ad82b9013000958=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(10,19),(10,20),(10,21),(10,22),(10,23),(11,17),(11,18),(11,19),(11,20),(11,21),(11,22),(11,23)]
theorem checked : ∀ v∈pairs,¬possible 33 994 (known 31) (family 33 30 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_10_19
  · exact case_10_20
  · exact case_10_21
  · exact case_10_22
  · exact case_10_23
  · exact case_11_17
  · exact case_11_18
  · exact case_11_19
  · exact case_11_20
  · exact case_11_21
  · exact case_11_22
  · exact case_11_23

#print axioms checked
end CortesCompactosDosOtimos31Parte2
