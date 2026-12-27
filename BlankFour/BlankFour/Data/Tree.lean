import BlankFour.Data.R01
import BlankFour.Data.R09
import BlankFour.Data.R0b
import BlankFour.Data.R11
import BlankFour.Data.R14
import BlankFour.Data.R15
import BlankFour.Data.R16
import BlankFour.Data.R17
import BlankFour.Data.R18
import BlankFour.Data.R19
import BlankFour.Data.R1a
import BlankFour.Data.R1b
import BlankFour.Data.R41
import BlankFour.Data.R49
import BlankFour.Data.R4b
import BlankFour.Data.R51
import BlankFour.Data.R52
import BlankFour.Data.R53
import BlankFour.Data.R58
import BlankFour.Data.R59
import BlankFour.Data.R5a
import BlankFour.Data.R5b
import BlankFour.Data.R81
import BlankFour.Data.R85
import BlankFour.Data.R89
import BlankFour.Data.R8b
import BlankFour.Data.R8d
import BlankFour.Data.R8f
import BlankFour.Data.R91
import BlankFour.Data.R92
import BlankFour.Data.R93
import BlankFour.Data.R94
import BlankFour.Data.R95
import BlankFour.Data.R96
import BlankFour.Data.R97
import BlankFour.Data.R98
import BlankFour.Data.R99
import BlankFour.Data.R9b
import BlankFour.Data.R9c
import BlankFour.Data.R9d
import BlankFour.Data.R9e
import BlankFour.Data.R9f
import BlankFour.Data.Ra1
import BlankFour.Data.Ra5
import BlankFour.Data.Ra8
import BlankFour.Data.Ra9
import BlankFour.Data.Rac
import BlankFour.Data.Rad
import BlankFour.Data.Rae
import BlankFour.Data.Raf
import BlankFour.Data.Rb0
import BlankFour.Data.Rb1
import BlankFour.Data.Rb4
import BlankFour.Data.Rb5
import BlankFour.Data.Rb8
import BlankFour.Data.Rb9
import BlankFour.Data.Rbc
import BlankFour.Data.Rbd
import BlankFour.Data.Rbe
import BlankFour.Data.Rbf

/-! First-use search tree, checked by kernel reduction. -/

namespace BusyBeaver.BlankFour
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def planR0 : Plan := (.row 0x1000103f810800103f810010003f810420003f810018003f810000203f81 [planR01,
  planR09,
  planR0b])

theorem okR0 : search 6 planR0 16407 2 0 0 1 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planR0b) (u:=17271) (v:=3) (s:=2) (x:=1) (y:=0) (j:=3) rfl (by decide +kernel) okR0b)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR09) (u:=17207) (v:=3) (s:=2) (x:=0) (y:=2) (j:=3) rfl (by decide +kernel) okR09)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR01) (u:=16951) (v:=2) (s:=1) (x:=1) (y:=1) (j:=4) rfl (by decide +kernel) okR01)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  rfl

def planR1 : Plan := (.row 0x40001380013000128001200011800110003080030020003f820000204180 [planR11,
  planR14,
  planR15,
  planR16,
  planR17,
  planR18,
  planR19,
  planR1a,
  planR1b])

theorem okR1 : search 6 planR1 17431 2 0 0 3 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planR1b) (u:=18295) (v:=3) (s:=2) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okR1b)
  refine all_more ?_ ?_
  · exact (via (part:=planR1a) (u:=18263) (v:=3) (s:=2) (x:=0) (y:=1) (j:=3) rfl (by decide +kernel) okR1a)
  refine all_more ?_ ?_
  · exact (via (part:=planR19) (u:=18231) (v:=3) (s:=2) (x:=0) (y:=6) (j:=3) rfl (by decide +kernel) okR19)
  refine all_more ?_ ?_
  · exact (via (part:=planR18) (u:=18199) (v:=3) (s:=2) (x:=0) (y:=4) (j:=3) rfl (by decide +kernel) okR18)
  refine all_more ?_ ?_
  · exact (via (part:=planR17) (u:=18167) (v:=2) (s:=1) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okR17)
  refine all_more ?_ ?_
  · exact (via (part:=planR16) (u:=18135) (v:=2) (s:=1) (x:=0) (y:=1) (j:=3) rfl (by decide +kernel) okR16)
  refine all_more ?_ ?_
  · exact (via (part:=planR15) (u:=18103) (v:=2) (s:=1) (x:=1) (y:=7) (j:=5) rfl (by decide +kernel) okR15)
  refine all_more ?_ ?_
  · exact (via (part:=planR14) (u:=18071) (v:=2) (s:=1) (x:=1) (y:=5) (j:=5) rfl (by decide +kernel) okR14)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR11) (u:=17975) (v:=2) (s:=1) (x:=1) (y:=3) (j:=4) rfl (by decide +kernel) okR11)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  rfl

def planR4 : Plan := (.row 0x1000103f810800103f810010003f810408103f810018003f810000303f81 [planR41,
  planR49,
  planR4b])

theorem okR4 : search 6 planR4 20503 2 1 0 1 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planR4b) (u:=905239) (v:=3) (s:=2) (x:=1) (y:=0) (j:=3) rfl (by decide +kernel) okR4b)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR49) (u:=839703) (v:=3) (s:=2) (x:=0) (y:=2) (j:=3) rfl (by decide +kernel) okR49)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR41) (u:=577559) (v:=2) (s:=0) (x:=0) (y:=3) (j:=5) rfl (by decide +kernel) okR41)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  rfl

def planR5 : Plan := (.row 0x300012800120001180010018003f82040810408110001080010000304180 [planR51,
  planR52,
  planR53,
  planR58,
  planR59,
  planR5a,
  planR5b])

theorem okR5 : search 6 planR5 21527 2 1 0 3 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planR5b) (u:=906263) (v:=3) (s:=2) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okR5b)
  refine all_more ?_ ?_
  · exact (via (part:=planR5a) (u:=873495) (v:=3) (s:=2) (x:=0) (y:=1) (j:=3) rfl (by decide +kernel) okR5a)
  refine all_more ?_ ?_
  · exact (via (part:=planR59) (u:=840727) (v:=3) (s:=2) (x:=0) (y:=6) (j:=3) rfl (by decide +kernel) okR59)
  refine all_more ?_ ?_
  · exact (via (part:=planR58) (u:=807959) (v:=3) (s:=2) (x:=0) (y:=4) (j:=3) rfl (by decide +kernel) okR58)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR53) (u:=644119) (v:=2) (s:=0) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okR53)
  refine all_more ?_ ?_
  · exact (via (part:=planR52) (u:=611351) (v:=2) (s:=0) (x:=0) (y:=1) (j:=3) rfl (by decide +kernel) okR52)
  refine all_more ?_ ?_
  · exact (via (part:=planR51) (u:=578583) (v:=2) (s:=0) (x:=0) (y:=7) (j:=5) rfl (by decide +kernel) okR51)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  rfl

def planR8 : Plan := (.row 0x2800103f812000103f811800103f811000103f810010003f810800203f810018003f810000203f81 [planR81,
  planR85,
  planR89,
  planR8b,
  planR8d,
  planR8f])

theorem okR8 : search 6 planR8 24599 3 2 0 1 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planR8f) (u:=1040211991) (v:=4) (s:=3) (x:=1) (y:=0) (j:=3) rfl (by decide +kernel) okR8f)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR8d) (u:=973103127) (v:=4) (s:=3) (x:=0) (y:=2) (j:=3) rfl (by decide +kernel) okR8d)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR8b) (u:=905994263) (v:=3) (s:=2) (x:=1) (y:=0) (j:=3) rfl (by decide +kernel) okR8b)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR89) (u:=838885399) (v:=3) (s:=2) (x:=0) (y:=2) (j:=3) rfl (by decide +kernel) okR89)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR85) (u:=704667671) (v:=3) (s:=2) (x:=0) (y:=4) (j:=4) rfl (by decide +kernel) okR85)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR81) (u:=570449943) (v:=3) (s:=1) (x:=1) (y:=1) (j:=4) rfl (by decide +kernel) okR81)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  rfl

def planR9 : Plan := (.row 0x680016000158001500014800203f8240001380013000128001200021800210001080010000204180 [planR91,
  planR92,
  planR93,
  planR94,
  planR95,
  planR96,
  planR97,
  planR98,
  planR99,
  planR9b,
  planR9c,
  planR9d,
  planR9e,
  planR9f])

theorem okR9 : search 6 planR9 25623 3 2 0 3 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planR9f) (u:=1040213015) (v:=4) (s:=3) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okR9f)
  refine all_more ?_ ?_
  · exact (via (part:=planR9e) (u:=1006658583) (v:=4) (s:=3) (x:=0) (y:=1) (j:=3) rfl (by decide +kernel) okR9e)
  refine all_more ?_ ?_
  · exact (via (part:=planR9d) (u:=973104151) (v:=4) (s:=3) (x:=0) (y:=6) (j:=3) rfl (by decide +kernel) okR9d)
  refine all_more ?_ ?_
  · exact (via (part:=planR9c) (u:=939549719) (v:=4) (s:=3) (x:=0) (y:=4) (j:=3) rfl (by decide +kernel) okR9c)
  refine all_more ?_ ?_
  · exact (via (part:=planR9b) (u:=905995287) (v:=3) (s:=2) (x:=3) (y:=0) (j:=4) rfl (by decide +kernel) okR9b)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR99) (u:=838886423) (v:=3) (s:=2) (x:=0) (y:=6) (j:=3) rfl (by decide +kernel) okR99)
  refine all_more ?_ ?_
  · exact (via (part:=planR98) (u:=805331991) (v:=3) (s:=2) (x:=0) (y:=4) (j:=3) rfl (by decide +kernel) okR98)
  refine all_more ?_ ?_
  · exact (via (part:=planR97) (u:=771777559) (v:=3) (s:=1) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okR97)
  refine all_more ?_ ?_
  · exact (via (part:=planR96) (u:=738223127) (v:=3) (s:=1) (x:=0) (y:=1) (j:=3) rfl (by decide +kernel) okR96)
  refine all_more ?_ ?_
  · exact (via (part:=planR95) (u:=704668695) (v:=3) (s:=2) (x:=0) (y:=14) (j:=4) rfl (by decide +kernel) okR95)
  refine all_more ?_ ?_
  · exact (via (part:=planR94) (u:=671114263) (v:=3) (s:=2) (x:=0) (y:=10) (j:=4) rfl (by decide +kernel) okR94)
  refine all_more ?_ ?_
  · exact (via (part:=planR93) (u:=637559831) (v:=3) (s:=0) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okR93)
  refine all_more ?_ ?_
  · exact (via (part:=planR92) (u:=604005399) (v:=3) (s:=0) (x:=0) (y:=1) (j:=3) rfl (by decide +kernel) okR92)
  refine all_more ?_ ?_
  · exact (via (part:=planR91) (u:=570450967) (v:=3) (s:=1) (x:=1) (y:=3) (j:=4) rfl (by decide +kernel) okR91)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  rfl

def planRa : Plan := (.row 0x38001300012800120001000800008018002100020010000100080020010100180001800000200181 [planRa1,
  planRa5,
  planRa8,
  planRa9,
  planRac,
  planRad,
  planRae,
  planRaf])

theorem okRa : search 6 planRa 26647 3 2 2 0 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planRaf) (u:=32532503) (v:=4) (s:=3) (x:=5) (y:=0) (j:=3) rfl (by decide +kernel) okRaf)
  refine all_more ?_ ?_
  · exact (via (part:=planRae) (u:=31483927) (v:=4) (s:=3) (x:=4) (y:=0) (j:=3) rfl (by decide +kernel) okRae)
  refine all_more ?_ ?_
  · exact (via (part:=planRad) (u:=30435351) (v:=4) (s:=3) (x:=1) (y:=2) (j:=3) rfl (by decide +kernel) okRad)
  refine all_more ?_ ?_
  · exact (via (part:=planRac) (u:=29386775) (v:=4) (s:=3) (x:=1) (y:=0) (j:=3) rfl (by decide +kernel) okRac)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planRa9) (u:=26241047) (v:=3) (s:=2) (x:=0) (y:=7) (j:=4) rfl (by decide +kernel) okRa9)
  refine all_more ?_ ?_
  · exact (via (part:=planRa8) (u:=25192471) (v:=3) (s:=2) (x:=0) (y:=1) (j:=4) rfl (by decide +kernel) okRa8)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planRa5) (u:=22046743) (v:=3) (s:=2) (x:=2) (y:=1) (j:=4) rfl (by decide +kernel) okRa5)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planRa1) (u:=17852439) (v:=3) (s:=1) (x:=3) (y:=1) (j:=4) rfl (by decide +kernel) okRa1)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  rfl

def planRb : Plan := (.row 0x48001400013800130001000800008028001200010010000100180011000100180001800800100001 [planRb0,
  planRb1,
  planRb4,
  planRb5,
  planRb8,
  planRb9,
  planRbc,
  planRbd,
  planRbe,
  planRbf])

theorem okRb : search 6 planRb 27671 3 2 3 0 2=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planRbf) (u:=32533527) (v:=4) (s:=3) (x:=7) (y:=0) (j:=3) rfl (by decide +kernel) okRbf)
  refine all_more ?_ ?_
  · exact (via (part:=planRbe) (u:=31484951) (v:=4) (s:=3) (x:=6) (y:=0) (j:=3) rfl (by decide +kernel) okRbe)
  refine all_more ?_ ?_
  · exact (via (part:=planRbd) (u:=30436375) (v:=4) (s:=3) (x:=1) (y:=3) (j:=3) rfl (by decide +kernel) okRbd)
  refine all_more ?_ ?_
  · exact (via (part:=planRbc) (u:=29387799) (v:=4) (s:=3) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okRbc)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planRb9) (u:=26242071) (v:=3) (s:=2) (x:=1) (y:=3) (j:=3) rfl (by decide +kernel) okRb9)
  refine all_more ?_ ?_
  · exact (via (part:=planRb8) (u:=25193495) (v:=3) (s:=2) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okRb8)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planRb5) (u:=22047767) (v:=3) (s:=1) (x:=1) (y:=3) (j:=3) rfl (by decide +kernel) okRb5)
  refine all_more ?_ ?_
  · exact (via (part:=planRb4) (u:=20999191) (v:=3) (s:=1) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okRb4)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planRb1) (u:=17853463) (v:=3) (s:=0) (x:=1) (y:=3) (j:=3) rfl (by decide +kernel) okRb1)
  refine all_more ?_ ?_
  · exact (via (part:=planRb0) (u:=16804887) (v:=3) (s:=0) (x:=1) (y:=1) (j:=3) rfl (by decide +kernel) okRb0)
  rfl

def planR : Plan := (.row 0x380013000128001200010008000080180011000100100001000800100001 [planR0,
  planR1,
  planR4,
  planR5,
  planR8,
  planR9,
  planRa,
  planRb])

theorem okR : search 7 planR 23 2 1 1 0 1=true := by
  refine search_more rfl ?_
  refine all_more ?_ ?_
  · exact (via (part:=planRb) (u:=27671) (v:=3) (s:=2) (x:=3) (y:=0) (j:=2) rfl (by decide +kernel) okRb)
  refine all_more ?_ ?_
  · exact (via (part:=planRa) (u:=26647) (v:=3) (s:=2) (x:=2) (y:=0) (j:=2) rfl (by decide +kernel) okRa)
  refine all_more ?_ ?_
  · exact (via (part:=planR9) (u:=25623) (v:=3) (s:=2) (x:=0) (y:=3) (j:=2) rfl (by decide +kernel) okR9)
  refine all_more ?_ ?_
  · exact (via (part:=planR8) (u:=24599) (v:=3) (s:=2) (x:=0) (y:=1) (j:=2) rfl (by decide +kernel) okR8)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR5) (u:=21527) (v:=2) (s:=1) (x:=0) (y:=3) (j:=2) rfl (by decide +kernel) okR5)
  refine all_more ?_ ?_
  · exact (via (part:=planR4) (u:=20503) (v:=2) (s:=1) (x:=0) (y:=1) (j:=2) rfl (by decide +kernel) okR4)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (by decide +kernel)
  refine all_more ?_ ?_
  · exact (via (part:=planR1) (u:=17431) (v:=2) (s:=0) (x:=0) (y:=3) (j:=2) rfl (by decide +kernel) okR1)
  refine all_more ?_ ?_
  · exact (via (part:=planR0) (u:=16407) (v:=2) (s:=0) (x:=0) (y:=1) (j:=2) rfl (by decide +kernel) okR0)
  rfl

end BusyBeaver.BlankFour
