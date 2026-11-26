import AesSboxMc

open AesSboxMc

def aesSbox30Depth4 : AndCircuit := {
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
    ⟨0x000000306f8, 0x00000028c18⟩,
    ⟨0x00000036b5d, 0x00000035ce5⟩,
    ⟨0x0000005d0fd, 0x0000001bd58⟩,
    ⟨0x00000076b5c, 0x0000001d0fc⟩,
    ⟨0x000000ed605, 0x000000f3140⟩,
    ⟨0x0000009d0fc, 0x000000b06f9⟩,
    ⟨0x00000535da6, 0x00000e5d146⟩,
    ⟨0x00000b68d30, 0x00000e5d134⟩,
    ⟨0x00000535c96, 0x00000e5d01c⟩,
    ⟨0x00000e5d1d4, 0x00000535c1c⟩,
    ⟨0x00000e5d15e, 0x00000535d5e⟩,
    ⟨0x00000185a19, 0x0000035e766⟩,
    ⟨0x00000185bc3, 0x0000035e69a⟩,
    ⟨0x00000185a9b, 0x0000035e69e⟩,
    ⟨0x000002dbc27, 0x00000185a1d⟩,
    ⟨0x00000185be1, 0x0000035e61c⟩,
    ⟨0x000009b31bd, 0x00000fd8b91⟩,
    ⟨0x0000066ba9c, 0x000009b3081⟩,
    ⟨0x0000066bae0, 0x000009b31f1⟩,
    ⟨0x000009b304d, 0x0000066ba1c⟩,
    ⟨0x000009b30fd, 0x00000fd8b6d⟩
  ],
  outMasks := #v[
    0x0163e7d047e,
    0x03cb19b02a4,
    0x04bd8803dec,
    0x0170580a506,
    0x0265199f329,
    0x000b4003cc3,
    0x0741be6db3b,
    0x003a3fdf617
  ]
}

theorem aesSbox30Depth4_stats :
    aesSbox30Depth4.gates.size = 30 ∧ aesSbox30Depth4.andDepth = 4 ∧ aesSbox30Depth4.isCausal = true := by
  decide +kernel

theorem aesSbox30Depth4_correct_lut : ∀ x : BitVec 8, aesSbox30Depth4.eval x = aesSboxLut x := by
  decide +kernel

theorem aesSbox30Depth4_correct_alg : ∀ x : BitVec 8, aesSbox30Depth4.eval x = aesSboxAlg x :=
  witness_eq_alg aesSbox30Depth4_correct_lut

theorem aesSbox30Depth4_breaks_mc31 : IsAesSboxWitness31 aesSbox30Depth4 :=
  ⟨by decide +kernel, aesSbox30Depth4_correct_lut⟩

theorem aesSbox30Depth4_beats_depth4 : IsAesSboxWitness32Depth4 aesSbox30Depth4 :=
  ⟨by decide +kernel, by decide +kernel, aesSbox30Depth4_correct_lut⟩

#print axioms aesSbox30Depth4_stats
#print axioms aesSbox30Depth4_correct_lut
#print axioms aesSbox30Depth4_correct_alg
#print axioms aesSbox30Depth4_breaks_mc31
#print axioms aesSbox30Depth4_beats_depth4
