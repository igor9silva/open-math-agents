import ContagensSimultaneasDasOrbitas101
namespace Erdos142AffineNormal
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142SquareExamples
open Erdos142AffineNormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def squareTree : SiteTree := (.join (.join (.join (.join (.join (.site 1) (.join (.site 4) (.site 5))) (.join (.site 6) (.join (.site 9) (.site 13)))) (.join (.join (.site 14) (.join (.site 16) (.site 17))) (.join (.site 19) (.join (.site 20) (.site 21))))) (.join (.join (.join (.site 22) (.join (.site 23) (.site 24))) (.join (.site 25) (.join (.site 30) (.site 31)))) (.join (.join (.site 33) (.join (.site 36) (.site 37))) (.join (.join (.site 43) (.site 45)) (.join (.site 47) (.site 49)))))) (.join (.join (.join (.join (.site 52) (.join (.site 54) (.site 56))) (.join (.site 58) (.join (.site 64) (.site 65)))) (.join (.join (.site 68) (.join (.site 70) (.site 71))) (.join (.site 76) (.join (.site 77) (.site 78))))) (.join (.join (.join (.site 79) (.join (.site 80) (.site 81))) (.join (.site 82) (.join (.site 84) (.site 85)))) (.join (.join (.site 87) (.join (.site 88) (.site 92))) (.join (.join (.site 95) (.site 96)) (.join (.site 97) (.site 100)))))))
def quarterTree : SiteTree := (.join (.join (.join (.join (.site 1) (.join (.site 5) (.site 16))) (.join (.site 19) (.join (.site 24) (.site 25)))) (.join (.join (.site 31) (.join (.site 36) (.site 37))) (.join (.site 52) (.join (.site 54) (.site 56))))) (.join (.join (.join (.site 58) (.join (.site 68) (.site 71))) (.join (.site 78) (.join (.site 79) (.site 80)))) (.join (.join (.site 81) (.join (.site 84) (.site 87))) (.join (.join (.site 88) (.site 92)) (.join (.site 95) (.site 97))))))
theorem sqSet : squareTree.points.toFinset=half := by decide +kernel
theorem sqNodup : squareTree.points.Nodup := by decide +kernel
theorem qtSet : quarterTree.points.toFinset=quarter := by decide +kernel
theorem qtNodup : quarterTree.points.Nodup := by decide +kernel
end Erdos142AffineNormal
