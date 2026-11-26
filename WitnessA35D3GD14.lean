import AesSboxSlp

/-!
# WitnessA35D3GD14: Kernel-Verified AES S-Box SLP (35 AND, AD=3, G=172, GD=14)

New minimum gate-depth record for A<=35, AND-depth 3 AES S-box circuits (GD=14, G=172, XX=137), strictly beating NIST usnistgov/Circuits A<=35/AD=3 minimum GD=15 (G=157).

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`      = 35
- `AND depth (AD)`= 3
- `#Gates (G)`    = 172 (35 AND + 102 XOR + 35 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 14
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace WitnessA35D3GD14

open AesSboxMc AesSboxSlp

def aesSbox_a35_ad3_g172_gd14 : SlpCircuit where
  gates := [
    ⟨.xnor,   0,   4⟩, -- w8: t1
    ⟨.xor ,   1,   3⟩, -- w9: t2
    ⟨.xor ,   0,   6⟩, -- w10: t3
    ⟨.xor ,   5,   7⟩, -- w11: t4
    ⟨.xor ,   1,   2⟩, -- w12: t5
    ⟨.xor ,   5,   6⟩, -- w13: t6
    ⟨.xor ,   4,   6⟩, -- w14: t7
    ⟨.xor ,  11,  10⟩, -- w15: t8
    ⟨.xor ,   4,   5⟩, -- w16: t9
    ⟨.xnor,   2,   4⟩, -- w17: t10
    ⟨.xnor,   3,   7⟩, -- w18: t11
    ⟨.xor ,  10,   3⟩, -- w19: t12
    ⟨.xor ,   5,   8⟩, -- w20: t13
    ⟨.xor ,   4,   9⟩, -- w21: t14
    ⟨.xnor,   8,   9⟩, -- w22: t15
    ⟨.xor ,  12,  10⟩, -- w23: t16
    ⟨.xnor,  13,   2⟩, -- w24: t17
    ⟨.xnor,  13,   1⟩, -- w25: t18
    ⟨.xor ,  13,  12⟩, -- w26: t19
    ⟨.xor ,  10,   1⟩, -- w27: t20
    ⟨.xor ,  14,   9⟩, -- w28: t21
    ⟨.xnor,  15,   2⟩, -- w29: t22
    ⟨.xor ,   0,   7⟩, -- w30: t23
    ⟨.xnor,  30,  14⟩, -- w31: t24
    ⟨.xor ,  11,   0⟩, -- w32: t25
    ⟨.xor ,  12,   5⟩, -- w33: t26
    ⟨.xnor,  19,  17⟩, -- w34: t27
    ⟨.xor ,  13,  21⟩, -- w35: t28
    ⟨.and ,  32,  17⟩, -- w36: a1
    ⟨.and ,  25,  22⟩, -- w37: a2
    ⟨.xor ,  36,  37⟩, -- w38: t29
    ⟨.xor ,  35,  38⟩, -- w39: t30
    ⟨.and ,  20,  26⟩, -- w40: a3
    ⟨.and ,  17,  29⟩, -- w41: a4
    ⟨.and ,  31,  21⟩, -- w42: a5
    ⟨.xor ,  42,  37⟩, -- w43: t31
    ⟨.xor ,  35,  15⟩, -- w44: t32
    ⟨.xor ,  40,  10⟩, -- w45: t33
    ⟨.and ,  18,   8⟩, -- w46: a6
    ⟨.xor ,  23,  46⟩, -- w47: t34
    ⟨.and ,  28,  15⟩, -- w48: a7
    ⟨.xor ,  19,  48⟩, -- w49: t35
    ⟨.xor ,  49,  46⟩, -- w50: t36
    ⟨.xor ,  49,  35⟩, -- w51: t37
    ⟨.xor ,  51,  42⟩, -- w52: t38
    ⟨.and ,  34,  14⟩, -- w53: a8
    ⟨.xor ,  53,  41⟩, -- w54: t39
    ⟨.xor ,  54,  50⟩, -- w55: t40
    ⟨.xor ,  54,  43⟩, -- w56: t41
    ⟨.xor ,   0,   2⟩, -- w57: t42
    ⟨.xor ,  15,  34⟩, -- w58: t43
    ⟨.xor ,  57,   5⟩, -- w59: t44
    ⟨.xor ,   2,   3⟩, -- w60: t45
    ⟨.xnor,  57,  18⟩, -- w61: t46
    ⟨.xor ,  61,  21⟩, -- w62: t47
    ⟨.xor ,  13,  60⟩, -- w63: t48
    ⟨.and ,  59,  60⟩, -- w64: a9
    ⟨.and ,  33,  63⟩, -- w65: a10
    ⟨.xor ,  65,  45⟩, -- w66: t49
    ⟨.and ,  24,  61⟩, -- w67: a11
    ⟨.xor ,  40,  67⟩, -- w68: t50
    ⟨.xor ,  68,  14⟩, -- w69: t51
    ⟨.xnor,  69,  18⟩, -- w70: t52
    ⟨.xor ,  69,  39⟩, -- w71: t53
    ⟨.xor ,  64,  48⟩, -- w72: t54
    ⟨.xnor,  31,  72⟩, -- w73: t55
    ⟨.xor ,  22,  72⟩, -- w74: t56
    ⟨.xor ,  72,  43⟩, -- w75: t57
    ⟨.xnor,  75,  62⟩, -- w76: t58
    ⟨.xnor,  75,  11⟩, -- w77: t59
    ⟨.xor ,  75,  32⟩, -- w78: t60
    ⟨.xnor,  75,  44⟩, -- w79: t61
    ⟨.xnor,  76,  22⟩, -- w80: t62
    ⟨.xnor,  58,  79⟩, -- w81: t63
    ⟨.xnor,  75,  19⟩, -- w82: t64
    ⟨.xor ,  47,  65⟩, -- w83: t65
    ⟨.xor ,  83,   1⟩, -- w84: t66
    ⟨.xor ,  68,  83⟩, -- w85: t67
    ⟨.xnor,  85,  17⟩, -- w86: t68
    ⟨.xor ,  69,  84⟩, -- w87: t69
    ⟨.xor ,  85,  27⟩, -- w88: t70
    ⟨.xor ,  85,   3⟩, -- w89: t71
    ⟨.xor ,  82,  23⟩, -- w90: t72
    ⟨.xnor,  72,  69⟩, -- w91: t73
    ⟨.and ,  75,  85⟩, -- w92: a12
    ⟨.and ,  86,  82⟩, -- w93: a13
    ⟨.and ,  79,  89⟩, -- w94: a14
    ⟨.and ,  88,  77⟩, -- w95: a15
    ⟨.and ,  87,  76⟩, -- w96: a16
    ⟨.xor ,  94,  95⟩, -- w97: t74
    ⟨.xor ,  52,  97⟩, -- w98: t75
    ⟨.xor ,  92,  95⟩, -- w99: t76
    ⟨.xor ,  93,  96⟩, -- w100: t77
    ⟨.xor ,  70,  93⟩, -- w101: t78
    ⟨.xor ,  74,  54⟩, -- w102: t79
    ⟨.xnor,  91,  56⟩, -- w103: t80
    ⟨.and ,  80, 103⟩, -- w104: a17
    ⟨.xor ,  66,  52⟩, -- w105: t81
    ⟨.xor , 105,  71⟩, -- w106: t82
    ⟨.xor , 105,  92⟩, -- w107: t83
    ⟨.xnor, 102,  86⟩, -- w108: t84
    ⟨.and ,  56, 108⟩, -- w109: a18
    ⟨.xor ,  55,  99⟩, -- w110: t85
    ⟨.xnor, 104, 109⟩, -- w111: t86
    ⟨.xor ,  97, 100⟩, -- w112: t87
    ⟨.xor ,  94, 101⟩, -- w113: t88
    ⟨.xnor, 110, 112⟩, -- w114: t89
    ⟨.and , 111, 114⟩, -- w115: a19
    ⟨.xor ,  73,  84⟩, -- w116: t90
    ⟨.xor ,  29,  86⟩, -- w117: t91
    ⟨.xor ,  58,  88⟩, -- w118: t92
    ⟨.xor ,  63,  87⟩, -- w119: t93
    ⟨.xnor,  61,  89⟩, -- w120: t94
    ⟨.xor ,  12,  76⟩, -- w121: t95
    ⟨.and , 121, 118⟩, -- w122: a20
    ⟨.and ,  81, 120⟩, -- w123: a21
    ⟨.and , 117,  78⟩, -- w124: a22
    ⟨.and , 119,  90⟩, -- w125: a23
    ⟨.xor , 122, 124⟩, -- w126: t96
    ⟨.xnor,  98, 126⟩, -- w127: t97
    ⟨.and ,  91, 116⟩, -- w128: a24
    ⟨.xor , 123,  99⟩, -- w129: t98
    ⟨.xor ,  38, 125⟩, -- w130: t99
    ⟨.xnor, 107, 125⟩, -- w131: t100
    ⟨.xnor, 106, 126⟩, -- w132: t101
    ⟨.xor , 132, 131⟩, -- w133: t102
    ⟨.xor ,  56, 128⟩, -- w134: t103
    ⟨.xor , 134, 104⟩, -- w135: t104
    ⟨.xnor, 134, 109⟩, -- w136: t105
    ⟨.and , 136, 131⟩, -- w137: a25
    ⟨.and , 135, 127⟩, -- w138: a26
    ⟨.and , 133, 135⟩, -- w139: a27
    ⟨.and , 132, 111⟩, -- w140: a28
    ⟨.xor , 139, 140⟩, -- w141: t106
    ⟨.xor , 137, 138⟩, -- w142: t107
    ⟨.xor , 140, 142⟩, -- w143: t108
    ⟨.xor , 129, 130⟩, -- w144: t109
    ⟨.xor , 113, 144⟩, -- w145: t110
    ⟨.xor , 114, 127⟩, -- w146: t111
    ⟨.and , 136, 112⟩, -- w147: a29
    ⟨.and , 135, 145⟩, -- w148: a30
    ⟨.and , 136, 146⟩, -- w149: a31
    ⟨.xnor, 143, 115⟩, -- w150: S1
    ⟨.xor , 149, 142⟩, -- w151: t112
    ⟨.xor ,  66,  55⟩, -- w152: t113
    ⟨.xor ,  16,  64⟩, -- w153: t114
    ⟨.xor , 153,  53⟩, -- w154: t115
    ⟨.xor , 154,  96⟩, -- w155: t116
    ⟨.xor , 152,  93⟩, -- w156: t117
    ⟨.xor , 155, 124⟩, -- w157: t118
    ⟨.xnor, 156, 124⟩, -- w158: t119
    ⟨.and , 111, 158⟩, -- w159: a32
    ⟨.xnor, 113, 157⟩, -- w160: t120
    ⟨.xnor, 157, 144⟩, -- w161: t121
    ⟨.xor , 158, 112⟩, -- w162: t122
    ⟨.and , 135, 162⟩, -- w163: a33
    ⟨.and , 160, 111⟩, -- w164: a34
    ⟨.and , 136, 161⟩, -- w165: a35
    ⟨.xnor, 148, 164⟩, -- w166: S6
    ⟨.xor , 159, 147⟩, -- w167: t123
    ⟨.xor , 140, 167⟩, -- w168: t124
    ⟨.xnor, 168, 139⟩, -- w169: S7
    ⟨.xor , 138, 164⟩, -- w170: t125
    ⟨.xor , 165, 170⟩, -- w171: t126
    ⟨.xor , 159, 163⟩, -- w172: t127
    ⟨.xor , 148, 165⟩, -- w173: t128
    ⟨.xor , 173, 172⟩, -- w174: S5
    ⟨.xor , 169, 173⟩, -- w175: S2
    ⟨.xor , 151, 168⟩, -- w176: S4
    ⟨.xor , 173, 141⟩, -- w177: S3
    ⟨.xor , 149, 172⟩, -- w178: t129
    ⟨.xor , 178, 171⟩ -- w179: S0
  ]
  outs := [179, 150, 175, 177, 176, 174, 166, 169]

theorem aesSbox_a35_ad3_g172_gd14_cert :
    IsAesSboxSlp aesSbox_a35_ad3_g172_gd14 35 3 172 14 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem aesSbox_a35_ad3_g172_gd14_cert_alg :
    ∀ x : BitVec 8, aesSbox_a35_ad3_g172_gd14.eval x = aesSboxAlg x :=
  aesSbox_a35_ad3_g172_gd14_cert.eq_alg

#print axioms aesSbox_a35_ad3_g172_gd14_cert

end WitnessA35D3GD14
