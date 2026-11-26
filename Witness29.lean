import AesSboxMc

open AesSboxMc

def aesSbox29 : AndCircuit := {
  gates := #[
    ⟨0x0000000015a, 0x000000001ba⟩,
    ⟨0x0000000006a, 0x00000000092⟩,
    ⟨0x00000000130, 0x00000000128⟩,
    ⟨0x000000001da, 0x00000000086⟩,
    ⟨0x00000000026, 0x00000000022⟩,
    ⟨0x000000001fc, 0x000000000a4⟩,
    ⟨0x00000000080, 0x0000000013c⟩,
    ⟨0x0000000004c, 0x000000000b0⟩,
    ⟨0x000000000cc, 0x0000000018c⟩,
    ⟨0x0000002e1bc, 0x00000028c18⟩,
    ⟨0x0000005d0fc, 0x000000306f8⟩,
    ⟨0x00000058ae0, 0x00000033140⟩,
    ⟨0x000000c0000, 0x00000018ae0⟩,
    ⟨0x00000140000, 0x0000001d0fc⟩,
    ⟨0x0000011d1be, 0x0000042e006⟩,
    ⟨0x00000533068, 0x0000042e074⟩,
    ⟨0x0000011d08e, 0x0000042e15c⟩,
    ⟨0x0000042e094, 0x0000011d004⟩,
    ⟨0x0000042e01e, 0x0000011d146⟩,
    ⟨0x00000228c1c, 0x00000098ac2⟩,
    ⟨0x00000228dc6, 0x00000098b3e⟩,
    ⟨0x00000228c9e, 0x00000098b3a⟩,
    ⟨0x000002b0786, 0x00000228c18⟩,
    ⟨0x00000228de4, 0x00000098bb8⟩,
    ⟨0x00000783744, 0x00000606cd4⟩,
    ⟨0x00000185b20, 0x00000783678⟩,
    ⟨0x00000185b5c, 0x00000783708⟩,
    ⟨0x000007836b4, 0x00000185ba0⟩,
    ⟨0x00000783604, 0x00000606c28⟩
  ],
  outMasks := #v[
    0x00b1f3933c7,
    0x01e58f8045d,
    0x025ec59ed10,
    0x00b82d975fa,
    0x01328faf5d0,
    0x0005a003cc3,
    0x03a0dc1ea7b,
    0x001d1e01152
  ]
}

theorem aesSbox29_stats :
    aesSbox29.gates.size = 29 ∧ aesSbox29.andDepth = 5 ∧ aesSbox29.isCausal = true := by
  decide +kernel

theorem aesSbox29_correct_lut : ∀ x : BitVec 8, aesSbox29.eval x = aesSboxLut x := by
  decide +kernel

theorem aesSbox29_correct_alg : ∀ x : BitVec 8, aesSbox29.eval x = aesSboxAlg x :=
  witness_eq_alg aesSbox29_correct_lut

theorem aesSbox29_breaks_mc31 : IsAesSboxWitness31 aesSbox29 :=
  ⟨by decide +kernel, aesSbox29_correct_lut⟩

#print axioms aesSbox29_stats
#print axioms aesSbox29_correct_lut
#print axioms aesSbox29_correct_alg
#print axioms aesSbox29_breaks_mc31
