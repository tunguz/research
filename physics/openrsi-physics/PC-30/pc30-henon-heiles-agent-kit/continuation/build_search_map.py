#!/usr/bin/env python3
"""Build the archive's numerical Poincaré map in a prepared search workspace."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile


def substitute(source, old, new, count):
    if source.count(old) != count:
        raise SystemExit("Unexpected source version in map.cpp")
    return source.replace(old, new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boost-include", type=Path, help="use Boost's 113-bit software float instead of GNU libquadmath")
    parser.add_argument("--cxx", help="C++17 compiler")
    args = parser.parse_args()
    path = Path("search/map.cpp")
    target = path.with_suffix(".so")
    if args.boost_include is None:
        subprocess.run([args.cxx or "g++", "-O3", "-std=gnu++17", "-shared", "-fPIC", str(path),
                        "-o", str(target), "-lquadmath"], check=True)
        return
    if not (args.boost_include / "boost/multiprecision/cpp_bin_float.hpp").is_file():
        sys.exit("--boost-include must contain boost/multiprecision/cpp_bin_float.hpp")
    source = path.read_text()
    source = substitute(source, "#include <quadmath.h>", """#include <boost/multiprecision/cpp_bin_float.hpp>
using Quad = boost::multiprecision::cpp_bin_float_quad;
static_assert(std::numeric_limits<Quad>::digits == 113);""", 1)
    source = substitute(source, "__float128", "Quad", 10)
    source = substitute(source, "return sqrtq(x);", "return sqrt(x);", 1)
    source = substitute(source, "strtoflt128(e,0), Y=strtoflt128(y,0),Q=strtoflt128(q,0)",
                        "Quad(e), Y=Quad(y),Q=Quad(q)", 2)
    source = substitute(source, "0.125Q", "Quad(0.125)", 4)
    source = substitute(source, 'quadmath_snprintf(res+64*j,64,"%.35Qg",a[j]);',
                        'std::snprintf(res+64*j,64,"%s",a[j].str(35).c_str());', 2)
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / "map.cpp"
        copy.write_text(source)
        subprocess.run([args.cxx or "c++", "-O3", "-std=c++17", "-shared", "-fPIC",
                        "-I", str(args.boost_include), str(copy), "-o", str(target)], check=True)


if __name__ == "__main__":
    main()
