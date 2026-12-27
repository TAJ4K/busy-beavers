import BlankFour.Root
import BlankFour.GrammarProof
import BlankFour.Data.Grammars
import BlankFour.Champion
import BlankFour.RunnerUp
import BlankFour.Carry
import BlankFour.Double

/-!
Every exceptional table has its own proof. The 113 explicit grammars
and four counters never blank. The two remaining tables are the leaders.
-/
namespace BusyBeaver.BlankFour

private theorem cons_resolved {x : Nat} {xs : List Nat}
    (a : Resolved x) (b : ∀ m ∈ xs, Resolved m) : ∀ m ∈ x::xs, Resolved m := by
  intro m h
  rcases List.mem_cons.mp h with rfl|h
  · exact a
  · exact b _ h

set_option maxRecDepth 4096 in
theorem exceptions : Exceptions := by
  unfold Exceptions special
  refine cons_resolved (Gram.resolve Gram.g427df6a97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g4b71fe297_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g4bf1d4717_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g4e9bf6617_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g4ed1fef17_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g53b2d6637_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g57b196257_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8025dcee97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8025deee97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g802fdf6eb7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8473dfe657_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g84abfb6717_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g84e7df6f97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g84e7dfef97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g84e9bf6797_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g856ffeeb57_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g85a3fd67b7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g86391d6f37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g87bfda6e97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g87bfdcee97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8cb5dbeb37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8cf3dc5657_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8e3969e757_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8f2fd9ea17_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8f3b8b6e57_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g8f41e86a17_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g946bcf6017_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g952bfe6757_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g95a1996bd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g95bb986bd7_ok) ?_
  refine cons_resolved Double.long ?_
  refine cons_resolved Double.short ?_
  refine cons_resolved (Gram.resolve Gram.g96e91f6f37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g96eb2e6777_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g97b1dde677_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g97c1cc56d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g97f1cee697_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g97f1dde677_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g9d63fb6717_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g9eb3f86297_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g9f41ea6eb7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g9ff3ca6257_ok) ?_
  refine cons_resolved (Gram.resolve Gram.g9ff3ca6657_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ga43dd06b37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ga46ddd4737_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ga47919e757_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ga4e9ff6617_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ga5792d6677_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ga6a75e6ed7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ga6a75e6fd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gac6df9eb97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gac75f9eb97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gacf1dd6e77_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gacf7db6257_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gacfdcc6e17_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gadbb986a57_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gaf63ea6e77_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gaf679a6fd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gaf67ea6e77_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gaf67ea6f77_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gaf67ea6fd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gaf733b63d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gafa7da6f57_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb4a1996bd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb4a19d6bd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb4a19e6bd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb4b1d9e777_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb4e30f66b7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb563ed62d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb5a1996bd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb6391fe777_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb661df6b77_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb6791fef37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb7a30d6797_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gb7b1d9e777_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gbc65f86e97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc02f1d6f97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc425db6f97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc4e9cf6657_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc4f9ffe657_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc4f9ffe757_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc52b3e66d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc56b19e3d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc66519ef97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gc6792de637_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gcc23da6e57_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gcd61db6e37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gce255eef57_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gcee11eebd7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gcf750f6e37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gd02f5f4717_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gd5eb3867d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gd72b3867d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gdc616fc717_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gdca9fee757_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gdca9fee7d7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gdda91f4337_ok) ?_
  refine cons_resolved second_case ?_
  refine cons_resolved (Gram.resolve Gram.ge463fbef37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge46bc96777_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge46dd96b17_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge46ddd4737_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge475f9ef37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge47dfbef37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge4b1d9e7f7_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge567fe6817_ok) ?_
  refine cons_resolved (Gram.resolve Gram.ge5bf0d6e37_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gec799b6eb7_ok) ?_
  refine cons_resolved Carry.first ?_
  refine cons_resolved (Gram.resolve Gram.ged793d6677_ok) ?_
  refine cons_resolved (Gram.resolve Gram.geda1996bd7_ok) ?_
  refine cons_resolved Carry.other ?_
  refine cons_resolved (Gram.resolve Gram.gee633e6257_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gf471d9eb77_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gf4ebcee617_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gf4ebfee617_ok) ?_
  refine cons_resolved record_case ?_
  refine cons_resolved (Gram.resolve Gram.gfce39f6a97_ok) ?_
  refine cons_resolved (Gram.resolve Gram.gfe7119efd7_ok) ?_
  simp

end BusyBeaver.BlankFour
