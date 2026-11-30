import ArvoreComExclusaoDeOtimos
import DominiosDoTracoNormalizado

namespace Erdos142OptimizerSearch
open Finset Erdos142DomainProof

def template (p c j : ℕ) : List ℕ :=
  (3-c+j*p)::((List.range p).map (fun i => c+p+i*p))

def regular (p : ℕ) : List (List ℕ) :=
  [1,2].flatMap fun c => (List.range (p+2)).map (template p c)

def extraSeven : List (List ℕ) := [
  [2,6,15,22,29,36,43,50],
  [2,10,15,22,29,36,43,50],
  [6,15,22,23,29,36,43,50],
  [8,11,18,25,32,39,46,51],
  [8,13,20,27,34,41,48,51],
  [9,12,19,26,33,40,47,50],
  [9,14,15,22,29,36,43,50],
  [9,16,23,30,36,37,44,53],
  [9,16,23,30,37,44,45,50],
  [9,16,23,30,37,44,49,57],
  [9,16,23,30,37,44,53,57]]

def extraThirteen : List (List ℕ) := [
  [14,21,34,47,60,73,86,99,112,125,138,151,164,171]]

def known (p : ℕ) : List (List ℕ) :=
  regular p ++ (if p=7 then extraSeven else if p=13 then extraThirteen else [])

theorem listed_template {p c j : ℕ} (box : c∈Icc 1 2) (jp : j<p+2) : template p c j∈known p := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨c,?_,List.mem_map.mpr ⟨j,List.mem_range.mpr jp,rfl⟩⟩
  obtain ⟨lo,hi⟩:=mem_Icc.mp box
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end Erdos142OptimizerSearch
