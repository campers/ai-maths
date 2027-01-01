"""Reproduce the 61 values plotted in the three-exponent paper."""
from math import floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from product_tail import bracket

if __name__ == "__main__":
    endpoints = (66822, 197044, 226779, 987917, 1069106, 1300000)
    points = [endpoints[0]]
    for a, b in zip(endpoints, endpoints[1:]):
        points.extend(a+((b-a)*i)//12 for i in range(1, 13))
    print("#let samples = (")
    for N in points:
        low, high, _ = bracket(N, 16)
        assert floor(low*10**10) == floor(high*10**10)
        print(f"  ({N}, 0.{floor(low*10**10):010d}),")
    print(")")
