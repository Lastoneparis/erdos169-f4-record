module

public import K3.Blocks

@[expose] public section

namespace K3

def dig0 : ℕ × List ℕ := (275, [0, 5, 8, 18, 19, 23, 26, 40, 43, 49, 50, 56, 59, 65, 66, 70, 85, 88, 96, 101, 103, 108, 116, 119, 134, 138, 139, 145, 148, 154, 155, 161, 164, 178, 181, 185, 186, 196, 199, 204])
def dig1 : ℕ × List ℕ := (3, [0, 1])
def dig2 : ℕ × List ℕ := (275, [0, 1, 3, 10, 15, 16, 21, 33, 35, 36, 38, 46, 47, 52, 53, 80, 81, 86, 87, 95, 97, 98, 100, 112, 117, 118, 123, 130, 132, 133, 140, 170, 176, 192, 202, 206, 216, 232, 238, 268])
def alphabet : List (ℕ × List ℕ) := [dig0, dig1, dig2]

def blk0 : Block := ⟨0, [], [0, 1, 3, 4, 9, 10, 12, 13], 0⟩
def blk1 : Block := ⟨27, [], [0, 1, 3, 4, 9, 10, 12, 13], 0⟩
def blk2 : Block := ⟨81, [], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40], 0⟩
def blk3 : Block := ⟨243, [], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40, 81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121], 0⟩
def blk4 : Block := ⟨729, [], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40, 81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121, 243, 244, 246, 247, 252, 253, 255, 256, 270, 271, 273, 274, 279, 280, 282, 283, 324, 325, 327, 328, 333, 334, 336, 337, 351, 352, 354, 355, 360, 361, 363, 364], 0⟩
def blk5 : Block := ⟨2398, [dig0, dig1], [0, 1], 0⟩
def blk6 : Block := ⟨7482, [dig0, dig1, dig1], [0, 1], 0⟩
def blk7 : Block := ⟨22523, [dig0, dig1, dig1], [0, 1, 3, 4], 0⟩
def blk8 : Block := ⟨67455, [dig0, dig1, dig1], [0, 1, 3, 4, 9, 10, 12, 13], 0⟩
def blk9 : Block := ⟨201869, [dig2, dig1, dig1], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40], 0⟩
def blk10 : Block := ⟨661106, [dig2, dig0], [0, 1, 3, 4], 1⟩
def blk11 : Block := ⟨2059468, [dig2, dig0, dig1, dig1], [0, 1], 1⟩
def blk12 : Block := ⟨6197923, [dig2, dig0], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40], 1⟩
def blk13 : Block := ⟨18558583, [dig2, dig0, dig1], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40], 1⟩
def blk14 : Block := ⟨55531153, [dig2, dig2], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40, 81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121, 243, 244, 246, 247, 252, 253, 255, 256, 270, 271, 273, 274, 279, 280, 282, 283, 324, 325, 327, 328, 333, 334, 336, 337, 351, 352, 354, 355, 360, 361, 363, 364], 1⟩
def blk15 : Block := ⟨181821590, [dig2, dig2, dig0], [0, 1, 3, 4], 2⟩
def blk16 : Block := ⟨566371402, [dig2, dig2, dig0], [0, 1, 3, 4, 9, 10, 12, 13], 2⟩
def blk17 : Block := ⟨1704464491, [dig2, dig2, dig0], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40], 2⟩
def blk18 : Block := ⟨5103681919, [dig2, dig2, dig2], [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40, 81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121], 2⟩
def blk19 : Block := ⟨15280890525, [dig0, dig0, dig0, dig1, dig1, dig1, dig1, dig1], [0, 1], 2⟩
def blk20 : Block := ⟨50001045634, [dig0, dig0, dig0, dig0, dig1], [0, 1], 3⟩
def blk21 : Block := ⟨155742528868, [dig0, dig0, dig0, dig0, dig1, dig1], [0, 1], 3⟩
def blk22 : Block := ⟨468698806595, [dig0, dig0, dig0, dig0, dig1, dig1, dig1], [0, 1], 3⟩
def blk23 : Block := ⟨1403444955799, [dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1], [0, 1], 3⟩
def blk24 : Block := ⟨4199438035457, [dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1, dig1], [0, 1], 3⟩
def blk25 : Block := ⟨13747480690566, [dig0, dig0, dig0, dig0, dig0, dig1], [0, 1], 4⟩
def blk26 : Block := ⟨42826388580050, [dig0, dig0, dig0, dig0, dig0, dig1, dig1], [0, 1], 4⟩
def blk27 : Block := ⟨128886558096459, [dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1], [0, 1], 4⟩
def blk28 : Block := ⟨385936135410527, [dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1], [0, 1], 4⟩
def blk29 : Block := ⟨1154823004882413, [dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1, dig1], [0, 1], 4⟩
def blk30 : Block := ⟨3780534735037522, [dig0, dig0, dig0, dig0, dig0, dig0, dig1], [0, 1], 5⟩
def blk31 : Block := ⟨11777234404645756, [dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1], [0, 1], 5⟩
def blk32 : Block := ⟨35443758566790371, [dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1], [0, 1], 5⟩
def blk33 : Block := ⟨106132347418423351, [dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1], [0, 1], 5⟩
def blk34 : Block := ⟨317576146703720561, [dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1, dig1], [0, 1], 5⟩
def blk35 : Block := ⟨1039646872496375670, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1], [0, 1], 6⟩
def blk36 : Block := ⟨3238739281638640154, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1], [0, 1], 6⟩
def blk37 : Block := ⟨9747033246589466667, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1], [0, 1], 6⟩
def blk38 : Block := ⟨29186394821510650943, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1], [0, 1], 6⟩
def blk39 : Block := ⟨87333438906411613245, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1, dig1], [0, 1], 6⟩
def blk40 : Block := ⟨285902888499391768354, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1], [0, 1], 7⟩
def blk41 : Block := ⟨890653301013514501588, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1], [0, 1], 7⟩
def blk42 : Block := ⟨2680434139937880252035, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1], [0, 1], 7⟩
def blk43 : Block := ⟨8026258570166982846679, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1], [0, 1], 7⟩
def blk44 : Block := ⟨24016695687766301317217, [dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig0, dig1, dig1, dig1, dig1, dig1], [0, 1], 7⟩

/-- the 45 blocks, highest first -/
def blocks : List Block := [blk44, blk43, blk42, blk41, blk40, blk39, blk38, blk37, blk36, blk35, blk34, blk33, blk32, blk31, blk30, blk29, blk28, blk27, blk26, blk25, blk24, blk23, blk22, blk21, blk20, blk19, blk18, blk17, blk16, blk15, blk14, blk13, blk12, blk11, blk10, blk9, blk8, blk7, blk6, blk5, blk4, blk3, blk2, blk1, blk0]

/-- value computed by the untrusted generator (re-checked by the kernel) -/
def expectedLB : ℕ := 3025457447346679422673757715999028579269544164

end K3
