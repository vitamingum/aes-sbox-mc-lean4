import AesSboxSlp

/-!
# WitnessA28D4G132: Kernel-Verified AES S-Box SLP (28 AND, AD=4, G=132, GD=22)

New minimum total-gate record for A=28, AND-depth 4 AES S-box circuits (G=132, GD=22, XX=104), strictly beating NIST usnistgov/Circuits A=28/AD=4 minimum G=134 (GD=20, XX=106).

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`      = 28
- `AND depth (AD)`= 4
- `#Gates (G)`    = 132 (28 AND + 64 XOR + 40 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 22
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace WitnessA28D4G132

open AesSboxMc AesSboxSlp

def aesSbox_a28_ad4_g132_gd22 : SlpCircuit where
  gates := [
    ⟨.xor ,   5,   6⟩, -- w8: t1
    ⟨.xor ,   0,   3⟩, -- w9: t2
    ⟨.xnor,   8,   4⟩, -- w10: t3
    ⟨.xor ,  10,   1⟩, -- w11: t4
    ⟨.xnor,   2,   7⟩, -- w12: t5
    ⟨.xnor,  12,   1⟩, -- w13: t6
    ⟨.xor ,  13,   6⟩, -- w14: t7
    ⟨.xor ,  14,   7⟩, -- w15: t8
    ⟨.xnor,  11,   7⟩, -- w16: t9
    ⟨.xnor,   0,   2⟩, -- w17: t10
    ⟨.xnor,   0,   5⟩, -- w18: t11
    ⟨.xnor,  14,   0⟩, -- w19: t12
    ⟨.xnor,  16,   0⟩, -- w20: t13
    ⟨.xnor,  10,   2⟩, -- w21: t14
    ⟨.xor ,   5,   9⟩, -- w22: t15
    ⟨.xnor,  22,  11⟩, -- w23: t16
    ⟨.xnor,  22,  10⟩, -- w24: t17
    ⟨.xnor,  22,   2⟩, -- w25: t18
    ⟨.xnor,  23,   8⟩, -- w26: t19
    ⟨.xnor,  23,   2⟩, -- w27: t20
    ⟨.xor ,   8,  12⟩, -- w28: t21
    ⟨.and ,   9,  11⟩, -- w29: a1
    ⟨.and ,  28,  10⟩, -- w30: a2
    ⟨.xor ,   1,  29⟩, -- w31: t22
    ⟨.xnor,  30,  26⟩, -- w32: t23
    ⟨.and ,   4,  23⟩, -- w33: a3
    ⟨.and ,  26,  12⟩, -- w34: a4
    ⟨.and ,  21,  20⟩, -- w35: a5
    ⟨.and ,  17,  25⟩, -- w36: a6
    ⟨.and ,  16,  14⟩, -- w37: a7
    ⟨.xor ,  34,  31⟩, -- w38: t24
    ⟨.xor ,  35,  32⟩, -- w39: t25
    ⟨.xor ,  30,  36⟩, -- w40: t26
    ⟨.xor ,  34,  37⟩, -- w41: t27
    ⟨.and ,  27,  18⟩, -- w42: a8
    ⟨.and ,  13,  19⟩, -- w43: a9
    ⟨.xor ,  33,  42⟩, -- w44: t28
    ⟨.xor ,  43,  39⟩, -- w45: t29
    ⟨.xor ,  41,  39⟩, -- w46: t30
    ⟨.xnor,  40,  38⟩, -- w47: t31
    ⟨.xnor,  44,  38⟩, -- w48: t32
    ⟨.xnor,  33,  45⟩, -- w49: t33
    ⟨.xor ,  40,  44⟩, -- w50: t34
    ⟨.xor ,  37,  45⟩, -- w51: t35
    ⟨.and ,  46,  47⟩, -- w52: a10
    ⟨.xnor,  52,  49⟩, -- w53: t36
    ⟨.xor ,  46,  49⟩, -- w54: t37
    ⟨.and ,  48,  49⟩, -- w55: a11
    ⟨.xnor,  55,  46⟩, -- w56: t38
    ⟨.xnor,  55,  53⟩, -- w57: t39
    ⟨.and ,  50,  53⟩, -- w58: a12
    ⟨.xnor,  58,  57⟩, -- w59: t40
    ⟨.and ,  50,  56⟩, -- w60: a13
    ⟨.and ,  57,  54⟩, -- w61: a14
    ⟨.and ,  49,  57⟩, -- w62: a15
    ⟨.xor ,  55,  60⟩, -- w63: t41
    ⟨.xor ,  61,  46⟩, -- w64: t42
    ⟨.xnor,  62,  27⟩, -- w65: t43
    ⟨.xor ,  62,  12⟩, -- w66: t44
    ⟨.xor ,  10,  59⟩, -- w67: t45
    ⟨.xor ,  62,  51⟩, -- w68: t46
    ⟨.xor ,  63,  15⟩, -- w69: t47
    ⟨.xnor,  27,  64⟩, -- w70: t48
    ⟨.xor ,  65,  59⟩, -- w71: t49
    ⟨.xnor,  63,  26⟩, -- w72: t50
    ⟨.xnor,  12,  63⟩, -- w73: t51
    ⟨.xnor,   4,  64⟩, -- w74: t52
    ⟨.xor ,  66,  23⟩, -- w75: t53
    ⟨.xor ,  36,  68⟩, -- w76: t54
    ⟨.xor ,   3,  63⟩, -- w77: t55
    ⟨.xor ,  32,  64⟩, -- w78: t56
    ⟨.xor ,  69,  70⟩, -- w79: t57
    ⟨.xor ,  20,  71⟩, -- w80: t58
    ⟨.xor ,  72,  71⟩, -- w81: t59
    ⟨.xnor,  28,  74⟩, -- w82: t60
    ⟨.xnor,  66,  71⟩, -- w83: t61
    ⟨.xnor,  48,  76⟩, -- w84: t62
    ⟨.xnor,  18,  73⟩, -- w85: t63
    ⟨.and ,  74,  66⟩, -- w86: a16
    ⟨.and ,  67,  72⟩, -- w87: a17
    ⟨.xnor,  73,  82⟩, -- w88: t64
    ⟨.xor ,  24,  80⟩, -- w89: t65
    ⟨.xor ,   7,  79⟩, -- w90: t66
    ⟨.xor ,  70,  81⟩, -- w91: t67
    ⟨.xor ,  17,  83⟩, -- w92: t68
    ⟨.xor ,  58,  87⟩, -- w93: t69
    ⟨.xnor,  11,  81⟩, -- w94: t70
    ⟨.xnor,  18,  81⟩, -- w95: t71
    ⟨.xnor,   6,  83⟩, -- w96: t72
    ⟨.xnor,  15,  83⟩, -- w97: t73
    ⟨.and ,  79,  80⟩, -- w98: a18
    ⟨.and ,  82,  75⟩, -- w99: a19
    ⟨.xor ,  65,  88⟩, -- w100: t74
    ⟨.xor ,  98,  93⟩, -- w101: t75
    ⟨.xnor,  73,  94⟩, -- w102: t76
    ⟨.xor ,   7,  91⟩, -- w103: t77
    ⟨.and ,  89,  90⟩, -- w104: a20
    ⟨.and ,  91,  88⟩, -- w105: a21
    ⟨.and ,  92,  69⟩, -- w106: a22
    ⟨.and ,  77,  96⟩, -- w107: a23
    ⟨.and ,  97,  85⟩, -- w108: a24
    ⟨.xnor,  25, 100⟩, -- w109: t78
    ⟨.xor ,  99, 105⟩, -- w110: t79
    ⟨.xor , 106, 101⟩, -- w111: S4
    ⟨.and ,  94, 100⟩, -- w112: a25
    ⟨.and , 102, 103⟩, -- w113: a26
    ⟨.xor , 104, 110⟩, -- w114: t80
    ⟨.xor , 111,  84⟩, -- w115: t81
    ⟨.xor ,   9, 109⟩, -- w116: t82
    ⟨.xor ,  99, 113⟩, -- w117: t83
    ⟨.xor , 113,  84⟩, -- w118: t84
    ⟨.and ,  81, 109⟩, -- w119: a27
    ⟨.xor , 119,  64⟩, -- w120: t85
    ⟨.xnor,  86, 114⟩, -- w121: S6
    ⟨.xor , 112, 115⟩, -- w122: t86
    ⟨.xor , 107, 118⟩, -- w123: t87
    ⟨.xor , 117,  51⟩, -- w124: t88
    ⟨.xor , 108, 114⟩, -- w125: t89
    ⟨.and , 116,  95⟩, -- w126: a28
    ⟨.xor ,  98, 120⟩, -- w127: t90
    ⟨.xnor, 121, 115⟩, -- w128: t91
    ⟨.xor ,  86, 122⟩, -- w129: t92
    ⟨.xor , 126, 117⟩, -- w130: t93
    ⟨.xor ,  93, 123⟩, -- w131: t94
    ⟨.xor ,  78, 124⟩, -- w132: t95
    ⟨.xor , 119, 125⟩, -- w133: t96
    ⟨.xor , 127, 128⟩, -- w134: S0
    ⟨.xor , 105, 129⟩, -- w135: S1
    ⟨.xor , 130, 131⟩, -- w136: S2
    ⟨.xor , 132, 129⟩, -- w137: S3
    ⟨.xor , 127, 131⟩, -- w138: S5
    ⟨.xor , 133, 123⟩ -- w139: S7
  ]
  outs := [134, 135, 136, 137, 111, 138, 121, 139]

theorem aesSbox_a28_ad4_g132_gd22_cert :
    IsAesSboxSlp aesSbox_a28_ad4_g132_gd22 28 4 132 22 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem aesSbox_a28_ad4_g132_gd22_cert_alg :
    ∀ x : BitVec 8, aesSbox_a28_ad4_g132_gd22.eval x = aesSboxAlg x :=
  aesSbox_a28_ad4_g132_gd22_cert.eq_alg

#print axioms aesSbox_a28_ad4_g132_gd22_cert

end WitnessA28D4G132
