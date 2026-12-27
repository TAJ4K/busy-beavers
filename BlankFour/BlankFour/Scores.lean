import BlankFour.Replay

/-! One explicit witness for each attainable score at most 2,566. -/
namespace BusyBeaver.BlankFour
open Blanking

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def witnesses : List (Nat × Nat) :=
  [ (3, 0x4217),
    (4, 0x4657),
    (5, 0xa46f7),
    (6, 0xa4237),
    (7, 0x8d257),
    (8, 0x8d657),
    (9, 0x240c4637),
    (10, 0x340cc6b7),
    (11, 0x351ae817),
    (12, 0x35906c17),
    (13, 0x240c46b7),
    (14, 0xe7c1d04337),
    (15, 0x2d1ae817),
    (16, 0x29bc6417),
    (17, 0xf741e06c17),
    (18, 0x31bdc6b7),
    (19, 0x359dc697),
    (20, 0x31bcc637),
    (21, 0xe7e9c06417),
    (22, 0x316dc6b7),
    (23, 0x31bcc697),
    (24, 0xf741f06c17),
    (25, 0x31bc46b7),
    (26, 0x359dc6b7),
    (27, 0x31b8d737),
    (28, 0xe7e9d06417),
    (29, 0xaf7df06817),
    (30, 0xee75e06c17),
    (31, 0x5bb9d46b7),
    (32, 0xe7ebc06417),
    (33, 0xa7f80c46b7),
    (34, 0x31bcc6b7),
    (35, 0xf741fdc697),
    (36, 0xa02b19e397),
    (37, 0xe7c15ec717),
    (38, 0xb5395cec17),
    (39, 0xe7c14ec737),
    (40, 0x4ff1c56d7),
    (41, 0xe7ebd06417),
    (42, 0xe5815fc737),
    (43, 0xe7fa0cc6b7),
    (44, 0xa6ebfe6417),
    (45, 0xc4f9bae417),
    (46, 0xc479bae417),
    (47, 0x9e7bbc4697),
    (48, 0xe6ebfa6417),
    (49, 0xdfe9de6417),
    (50, 0xc7b93dc237),
    (51, 0xaf61eb6817),
    (52, 0xe7c15ec737),
    (53, 0xc7f93dc237),
    (54, 0xf76dedc637),
    (55, 0xfe39bc46b7),
    (56, 0xc7776f6417),
    (57, 0xbef1fc4637),
    (58, 0xb77fcd46b7),
    (59, 0x96f1fcc697),
    (60, 0x8675d06e97),
    (61, 0xf66ddaec17),
    (62, 0xd77d5dc237),
    (63, 0xe7e3dae417),
    (64, 0xf76ffdc6b7),
    (65, 0xf76dfdc637),
    (66, 0xf777fcc6b7),
    (67, 0xae77db6817),
    (68, 0xb7f95c4717),
    (69, 0xaf77db6817),
    (70, 0xaf2ded4697),
    (71, 0xd77dfdc697),
    (72, 0xd5bd9dc637),
    (73, 0xb639bc46b7),
    (74, 0xd77d6fc717),
    (75, 0x9c63fa67d7),
    (76, 0xdfe91e6777),
    (77, 0xf7693fe777),
    (78, 0x952d1e6f37),
    (79, 0xfef1ccc6b7),
    (80, 0xf4f9dc57d7),
    (81, 0xa7f95c4737),
    (82, 0xd7f1dcc6b7),
    (83, 0xe6efbe4717),
    (84, 0xb7f91c56d7),
    (85, 0xfe39bcc6b7),
    (86, 0x9ef1f8d737),
    (87, 0xb77f0f66b7),
    (88, 0xc47bffe657),
    (89, 0xbc7fba6397),
    (90, 0xb7678f66d7),
    (91, 0xf5a39d63d7),
    (92, 0x9d311e6eb7),
    (93, 0xb7f95c4737),
    (94, 0x8675ddc6b7),
    (95, 0xf4fbcfc737),
    (96, 0xf5219eea57),
    (97, 0xf6a39bebb7),
    (98, 0xb7e3cae297),
    (99, 0xf4f9fc57f7),
    (100, 0xf661db6e77),
    (101, 0xe46bdfe6f7),
    (102, 0xe6effe4717),
    (103, 0xacb7db6b37),
    (104, 0xf663dd63d7),
    (105, 0xc467ccd7d7),
    (107, 0xf661d06b77),
    (109, 0xe46bdf67f7),
    (111, 0xe533fdc6b7),
    (114, 0xf6eb19e397),
    (116, 0x9db5ecd677),
    (119, 0xf661de6a77),
    (120, 0xf4f9fc5757),
    (121, 0xdfe14e4737),
    (123, 0x8d31cbefb7),
    (126, 0x8cbb9bef57),
    (131, 0xf5bb9be817),
    (133, 0xbff3ca6017),
    (135, 0xe53fbae017),
    (137, 0xe46bdf6777),
    (147, 0x87f3ca6277),
    (148, 0xa57119efb7),
    (156, 0xe47fb84717),
    (157, 0xf5a19eea57),
    (158, 0xe47fb86317),
    (162, 0x94f31f6697),
    (165, 0x97f1cde637),
    (167, 0xf5a198ebd7),
    (169, 0xf5bb986817),
    (171, 0xf4f9fc5777),
    (172, 0xf4f9dc57f7),
    (173, 0xfc799b6ad7),
    (199, 0xdda1996bd7),
    (217, 0xeda19f6bd7),
    (229, 0x9ff91c56d7),
    (232, 0xd7e15aef97),
    (284, 0x947fba6237),
    (319, 0xb4fb5f6677),
    (426, 0xacfb9b6a77),
    (455, 0x8f75ebeb37),
    (495, 0xbc7fba6237),
    (534, 0x8f75ebc737),
    (702, 0x8f75ef6b37),
    (704, 0x8f75ef6f37),
    (709, 0xf5bb3cd6d7),
    (711, 0x8f75ef4737),
    (976, 0xa5793c66d7),
    (2510, 0xf5bb98ea77),
    (2566, 0xaf67eb6a77) ]

def shortTimes := List.range' 3 103 ++
  [ 107, 109, 111, 114, 116, 119, 120, 121, 123, 126, 131, 133, 135, 137, 147, 148, 156, 157, 158, 162, 165, 167, 169, 171, 172, 173, 199, 217, 229, 232, 284, 319, 426, 455, 495, 534, 702, 704, 709, 711, 976, 2510, 2566 ]

def times := shortTimes ++ [66345,32779477]

def bits : List (Nat × Nat) → Nat
  | [] => 0
  | (t,_)::xs => (1 <<< t) ||| bits xs

theorem scores : witnesses.map Prod.fst=shortTimes := by decide +kernel
theorem mask_eq : mask=bits witnesses := by decide +kernel
theorem values : witnesses.all (fun z => testScore z.2 z.1)=true := by decide +kernel
theorem count : times.length=148 := by decide +kernel
theorem distinct : times.Nodup := by decide +kernel

theorem bit_iff (xs : List (Nat × Nat)) (t : Nat) :
    (bits xs).testBit t=true ↔ t∈xs.map Prod.fst := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    obtain ⟨u,m⟩ := x
    rw [bits,Nat.testBit_or]
    have one : Nat.testBit (1 <<< u) t=true ↔ t=u := by
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
      simp [eq_comm]
    simp only [Bool.or_eq_true,one,ih,List.map,List.mem_cons]

theorem short_iff (t : Nat) : mask.testBit t=true ↔ t∈shortTimes := by
  rw [mask_eq,bit_iff,scores]

theorem short_attained {t : Nat} (h : t∈shortTimes) : Time 4 t := by
  rw [←scores] at h
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨_,replay (table_fits z.2) (List.all_eq_true.mp values z mem)⟩

theorem missing_witness : CleansAt (table 0xf5bb986817) 169 ∧ table 0xf5bb986817 0 true=none := by
  exact ⟨replay (table_fits _) (by decide +kernel),by decide⟩

end BusyBeaver.BlankFour
